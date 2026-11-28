import Mathlib

set_option linter.unusedSectionVars false

/-!
# Characteristic polynomials of monomial matrices of metacyclic type

Complex model of the representations in Colantonio–Lauret (arXiv:2602.12939, Thm 4.1), summed over `J` blocks:
index type `J × ZMod d`; `A` acts diagonally by `ξ ^ val (k j * r ^ u)`, `B` acts by `ω₀ • S` with `S` the cyclic shift
`(j, u) ↦ (j, u + 1)` (conjugate to Wolf's `π_{k,l}` when `ω₀ ^ d = ω`). We prove: if `d` is prime and the multisets
`{k₁ j * r₁ ^ u}` and `{k₂ j * r₂ ^ u}` coincide, then `A₁ ^ a * B ^ b` and `A₂ ^ a * B ^ b` have the same
characteristic polynomial for all `a b` (`Theoreming.MonomialCharpoly.charpoly_eq`). Tools: `A^x`
is diagonal, `S A^x = A^{x r} S`, and when `1 - r^b` is a unit, `A^a B^b` is conjugate to `B^b`
(`charpoly_unit_case`). `relation` checks `B A = A^r B`; `example17` is the dimension-17 instance.

Origin: koolkao/cl-q53-isospectral-space-forms (`lean/Thm1.lean`, v0.5.0, DOI
10.5281/zenodo.24622705), by Ming-Chih Kao; namespace changed only.
-/

open Matrix Polynomial

namespace Theoreming.MonomialCharpoly

variable {R : Type*} [CommRing R] {m d : ℕ} [NeZero m] [NeZero d] {J : Type*} [Fintype J] [DecidableEq J]

/-- `ξ ^ val x`, a character of `ZMod m` when `ξ ^ m = 1`. -/
def ex (ξ : R) (x : ZMod m) : R := ξ ^ x.val

lemma ex_add {ξ : R} (hξ : ξ ^ m = 1) (x y : ZMod m) : ex ξ (x + y) = ex ξ x * ex ξ y := by
  unfold ex
  rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hξ]

lemma ex_zero (ξ : R) : ex ξ (0 : ZMod m) = 1 := by simp [ex]

/-- The cyclic shift on `J × ZMod d`. -/
def sh : Equiv.Perm (J × ZMod d) := Equiv.prodCongr (Equiv.refl J) (Equiv.addRight 1)

lemma sh_pow_apply (b : ℕ) (i : J × ZMod d) : ((sh : Equiv.Perm (J × ZMod d)) ^ b) i = (i.1, i.2 + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [sh, add_assoc]

/-- Diagonal matrix of `A^x`: entries `ξ ^ val (x * c i)`. -/
def Amat (ξ : R) (c : J × ZMod d → ZMod m) (x : ZMod m) : Matrix (J × ZMod d) (J × ZMod d) R :=
  diagonal fun i => ex ξ (x * c i)

/-- The shift matrix `S`. -/
def Smat : Matrix (J × ZMod d) (J × ZMod d) R := (sh : Equiv.Perm (J × ZMod d)).permMatrix R

/-- The matrix of `B`: `ω₀ • S`. -/
def Bmat (ω₀ : R) : Matrix (J × ZMod d) (J × ZMod d) R := ω₀ • Smat

/-- The coefficient function `c (j, u) = k j * r ^ val u`. -/
def cf (k : J → ZMod m) (r : ZMod m) : J × ZMod d → ZMod m := fun i => k i.1 * r ^ i.2.val

lemma Amat_mul {ξ : R} (hξ : ξ ^ m = 1) (c : J × ZMod d → ZMod m) (x y : ZMod m) :
    Amat ξ c x * Amat ξ c y = Amat ξ c (x + y) := by
  simp only [Amat, diagonal_mul_diagonal]
  congr 1; funext i; rw [add_mul, ex_add hξ]

lemma Amat_zero (ξ : R) (c : J × ZMod d → ZMod m) : Amat ξ c 0 = 1 := by
  simp [Amat, ex_zero]

lemma Amat_pow {ξ : R} (hξ : ξ ^ m = 1) (c : J × ZMod d → ZMod m) (a : ℕ) :
    Amat ξ c 1 ^ a = Amat ξ c (a : ZMod m) := by
  induction a with
  | zero => simp [Amat_zero]
  | succ a ih => rw [pow_succ, ih, Amat_mul hξ, Nat.cast_succ]

/-- `S * diagonal f = diagonal (f ∘ sh) * S`. -/
lemma Smat_mul_diagonal (f : J × ZMod d → R) :
    (Smat : Matrix (J × ZMod d) (J × ZMod d) R) * diagonal f = diagonal (f ∘ sh) * Smat := by
  ext i j
  simp only [Smat, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    submatrix_apply, id, diagonal_apply, Function.comp]
  by_cases h : sh i = j
  · subst h; simp
  · have h' : i ≠ (sh : Equiv.Perm (J × ZMod d)).symm j := fun e => h (by rw [e]; simp)
    simp [h, h']

lemma cf_sh {k : J → ZMod m} {r : ZMod m} (hr : r ^ d = 1) (i : J × ZMod d) :
    cf (d := d) k r (sh i) = r * cf k r i := by
  obtain ⟨j, u⟩ := i
  show k j * r ^ (u + 1).val = r * (k j * r ^ u.val)
  have key : r ^ (u + 1).val = r * r ^ u.val := by
    rw [ZMod.val_add, ← pow_eq_pow_mod _ hr, pow_add, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hr, pow_one,
      mul_comm]
  rw [key]; ring

/-- Conjugation of `A^x` by `S`. -/
lemma Smat_mul_Amat {ξ : R} {k : J → ZMod m} {r : ZMod m} (hr : r ^ d = 1) (x : ZMod m) :
    (Smat : Matrix (J × ZMod d) (J × ZMod d) R) * Amat ξ (cf k r) x = Amat ξ (cf k r) (x * r) * Smat := by
  rw [Amat, Smat_mul_diagonal, Amat]
  congr 2; funext i; simp only [Function.comp, cf_sh hr, mul_assoc]

lemma Smat_pow_mul_Amat {ξ : R} {k : J → ZMod m} {r : ZMod m} (hr : r ^ d = 1) (b : ℕ) (x : ZMod m) :
    (Smat : Matrix (J × ZMod d) (J × ZMod d) R) ^ b * Amat ξ (cf k r) x =
      Amat ξ (cf k r) (x * r ^ b) * Smat ^ b := by
  induction b generalizing x with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, mul_assoc, Smat_mul_Amat hr, ← mul_assoc, ih,
      show x * r * r ^ b = x * r ^ (b + 1) by ring, mul_assoc]

lemma Smat_pow (b : ℕ) :
    (Smat : Matrix (J × ZMod d) (J × ZMod d) R) ^ b = ((sh : Equiv.Perm (J × ZMod d)) ^ b).permMatrix R := by
  induction b with
  | zero => simp [Smat]
  | succ b ih => rw [pow_succ, ih, Smat, ← Matrix.permMatrix_mul, ← pow_succ']

lemma Smat_pow_d_mul (q : ℕ) : (Smat : Matrix (J × ZMod d) (J × ZMod d) R) ^ (d * q) = 1 := by
  rw [Smat_pow]
  have : ((sh : Equiv.Perm (J × ZMod d)) ^ (d * q)) = 1 :=
    Equiv.ext fun i => by rw [sh_pow_apply]; simp
  rw [this, Matrix.permMatrix_one]

/-- Case `gcd(b, d) = 1` (via `IsUnit (1 - r ^ b)`): `A^a B^b` is conjugate to `B^b`. -/
lemma charpoly_unit_case {ξ ω₀ : R} (hξ : ξ ^ m = 1) {k : J → ZMod m} {r : ZMod m} (hr : r ^ d = 1)
    (a b : ℕ) (hu : IsUnit (1 - r ^ b)) :
    Matrix.charpoly (Amat ξ (cf (d := d) k r) 1 ^ a * Bmat ω₀ ^ b) =
      Matrix.charpoly (Bmat (J := J) (d := d) ω₀ ^ b) := by
  obtain ⟨u, hu⟩ := hu
  set c : ZMod m := (a : ZMod m) * (u⁻¹ : (ZMod m)ˣ) with hc
  let U : (Matrix (J × ZMod d) (J × ZMod d) R)ˣ :=
    ⟨Amat ξ (cf k r) c, Amat ξ (cf k r) (-c),
      by rw [Amat_mul hξ, add_neg_cancel, Amat_zero], by rw [Amat_mul hξ, neg_add_cancel, Amat_zero]⟩
  have hUinv : (U.val)⁻¹ = Amat ξ (cf k r) (-c) := by rw [← Matrix.coe_units_inv]; rfl
  have hcu : c * (1 - r ^ b) = (a : ZMod m) := by
    rw [hc, ← hu, mul_assoc, Units.inv_mul, mul_one]
  have key : Amat ξ (cf k r) 1 ^ a * Bmat ω₀ ^ b = U.val * Bmat ω₀ ^ b * (U.val)⁻¹ := by
    rw [hUinv, Amat_pow hξ, Bmat]
    simp only [_root_.smul_pow, mul_smul_comm, smul_mul_assoc]
    congr 1
    show _ = Amat ξ (cf k r) c * Smat ^ b * Amat ξ (cf k r) (-c)
    rw [mul_assoc, Smat_pow_mul_Amat hr, ← mul_assoc, Amat_mul hξ]
    congr 2
    linear_combination -hcu
  rw [key, charpoly_units_conj]

lemma isUnit_one_sub_pow {r : ZMod m} (hr : r ^ d = 1) (h1 : IsUnit (r - 1)) (hd : d.Prime) (b : ℕ)
    (hb : ¬ d ∣ b) : IsUnit (1 - r ^ b) := by
  have hcop : Nat.Coprime b d := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hd).mpr hb)
  obtain ⟨e, -, he⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hd.one_lt
  have hre : (r ^ b) ^ e = r := by
    rw [← pow_mul, pow_eq_pow_mod _ hr, he, pow_one]
  have h2 : r - 1 = (∑ i ∈ Finset.range e, (r ^ b) ^ i) * (r ^ b - 1) := by
    rw [geom_sum_mul, hre]
  rw [h2] at h1
  have h3 := isUnit_of_mul_isUnit_right h1
  have h4 : 1 - r ^ b = -(r ^ b - 1) := by ring
  rw [h4]; exact h3.neg

/-- **Theorem 1, eigenvalue matching.** -/
theorem charpoly_eq {ξ ω₀ : R} (hξ : ξ ^ m = 1) (hd : d.Prime) {k₁ k₂ : J → ZMod m} {r₁ r₂ : ZMod m}
    (hr₁ : r₁ ^ d = 1) (hr₂ : r₂ ^ d = 1) (h₁ : IsUnit (r₁ - 1)) (h₂ : IsUnit (r₂ - 1))
    (hK : Multiset.map (cf (d := d) k₁ r₁) Finset.univ.val = Multiset.map (cf (d := d) k₂ r₂) Finset.univ.val)
    (a b : ℕ) :
    Matrix.charpoly (Amat ξ (cf (d := d) k₁ r₁) 1 ^ a * Bmat ω₀ ^ b) =
      Matrix.charpoly (Amat ξ (cf (d := d) k₂ r₂) 1 ^ a * Bmat ω₀ ^ b) := by
  by_cases hb : d ∣ b
  · obtain ⟨q, rfl⟩ := hb
    have hS : (Bmat ω₀ ^ (d * q) : Matrix (J × ZMod d) (J × ZMod d) R) = ω₀ ^ (d * q) • 1 := by
      rw [Bmat, _root_.smul_pow, Smat_pow_d_mul]
    rw [hS, Amat_pow hξ, Amat_pow hξ, Amat, Amat, mul_smul_comm, mul_one, mul_smul_comm, mul_one,
      ← diagonal_smul, ← diagonal_smul, charpoly_diagonal, charpoly_diagonal]
    have key : ∀ (g : ZMod m → R[X]), ∏ i, g (cf (d := d) k₁ r₁ i) = ∏ i, g (cf (d := d) k₂ r₂ i) := by
      intro g
      calc ∏ i, g (cf (d := d) k₁ r₁ i) = ((Finset.univ.val.map (cf (d := d) k₁ r₁)).map g).prod := by
            rw [Multiset.map_map]; rfl
        _ = ((Finset.univ.val.map (cf (d := d) k₂ r₂)).map g).prod := by rw [hK]
        _ = ∏ i, g (cf (d := d) k₂ r₂ i) := by rw [Multiset.map_map]; rfl
    simp only [Pi.smul_apply, smul_eq_mul]
    exact key (fun y => X - C (ω₀ ^ (d * q) * ex ξ ((a : ZMod m) * y)))
  · rw [charpoly_unit_case hξ hr₁ a b (isUnit_one_sub_pow hr₁ h₁ hd b hb),
      charpoly_unit_case hξ hr₂ a b (isUnit_one_sub_pow hr₂ h₂ hd b hb)]

/-- The matrices satisfy the defining relation `B A B⁻¹ = A ^ r` in the form `B A = A ^ r B`. -/
theorem relation {ξ ω₀ : R} (hξ : ξ ^ m = 1) {k : J → ZMod m} {r : ZMod m} (hr : r ^ d = 1) :
    (Bmat ω₀ : Matrix (J × ZMod d) (J × ZMod d) R) * Amat ξ (cf k r) 1 =
      Amat ξ (cf k r) 1 ^ r.val * Bmat ω₀ := by
  rw [Amat_pow hξ, Bmat, smul_mul_assoc, Smat_mul_Amat hr, mul_smul_comm, one_mul, ZMod.natCast_zmod_val]

/-- The dimension-17 example: `m = 91`, `d = 3`, `r₁ = 16`, `r₂ = 9`, `k = (1, 29, 22)` on both sides. -/
theorem example17 {ξ ω₀ : R} (hξ : ξ ^ 91 = 1) (a b : ℕ) :
    Matrix.charpoly (Amat (d := 3) ξ (cf (fun j : Fin 3 => ![1, 29, 22] j) (16 : ZMod 91)) 1 ^ a * Bmat ω₀ ^ b) =
      Matrix.charpoly (Amat (d := 3) ξ (cf (fun j : Fin 3 => ![1, 29, 22] j) (9 : ZMod 91)) 1 ^ a * Bmat ω₀ ^ b) :=
  charpoly_eq hξ Nat.prime_three (by decide) (by decide)
    (IsUnit.of_mul_eq_one (85 : ZMod 91) (by decide)) (IsUnit.of_mul_eq_one (57 : ZMod 91) (by decide))
    (by decide) a b

end Theoreming.MonomialCharpoly
