import Mathlib

/-!
# DFT injectivity relative to a set of primes

Let `T` be a set of primes `p ∣ N` with `p² ∤ N`.  A function on `ZMod N` vanishing at every `x`
divisible by some `p ∈ T`, whose additive Fourier coefficients vanish at every frequency prime to
all of `T`, is zero.  Proof: the coefficients at the other frequencies vanish too, by induction on
the number of `p ∈ T` dividing the frequency (sum over the fibre `k + (N/p) i`).
Main result: `Theoreming.DFT.eq_zero_of_dft_cop`. With `T` all prime factors of a squarefree `N` it
says: a function supported on units whose Fourier transform vanishes on units is zero.

Origin: koolkao/mo503314-two-primes (`lean/UnitDFT.lean`, v1.0.0, DOI 10.5281/zenodo.24618807), by
Ming-Chih Kao; namespace changed only.
-/

open Complex Finset

namespace Theoreming.DFT

variable {N : ℕ} [NeZero N]

local notation "e" => (ZMod.stdAddChar : AddChar (ZMod N) ℂ)

/-- `x` is prime to every `p ∈ T`. -/
def Cop (T : Finset ℕ) (x : ZMod N) : Prop := ∀ p ∈ T, (ZMod.cast x : ZMod p) ≠ 0

/-- The number of `p ∈ T` dividing `k`. -/
noncomputable def nuT (T : Finset ℕ) (k : ZMod N) : ℕ :=
  (T.filter (fun p ↦ (ZMod.cast k : ZMod p) = 0)).card

lemma cast_eq_zero_iff_dvd_val {p : ℕ} (k : ZMod N) : (ZMod.cast k : ZMod p) = 0 ↔ p ∣ k.val := by
  rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

lemma cop_of_nuT_eq_zero {T : Finset ℕ} {k : ZMod N} (h : nuT T k = 0) : Cop T k := by
  intro p hp hpk
  rw [nuT, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  exact h hp hpk

lemma e_eq_one_iff (y : ZMod N) : e y = 1 ↔ y = 0 := by
  constructor
  · intro h
    apply ZMod.injective_stdAddChar
    rw [h, AddChar.map_zero_eq_one]
  · rintro rfl; exact AddChar.map_zero_eq_one _

lemma nat_dvd_div_mul_iff {N p v : ℕ} (hN : 0 < N) (hp : 0 < p) (hpN : p ∣ N) :
    N ∣ N / p * v ↔ p ∣ v := by
  obtain ⟨k, rfl⟩ := hpN
  have hk : 0 < k := Nat.pos_of_mul_pos_left hN
  rw [Nat.mul_div_cancel_left k hp, mul_comm k v]
  exact Nat.mul_dvd_mul_iff_right hk

lemma nat_dvd_mul_iff_div {N q v : ℕ} (hq : 0 < q) (hqN : q ∣ N) :
    N ∣ q * v ↔ N / q ∣ v := by
  obtain ⟨k, rfl⟩ := hqN
  rw [Nat.mul_div_cancel_left k hq]
  exact Nat.mul_dvd_mul_iff_left hq

/-- `(N/p) * y = 0` iff `p ∣ y`. -/
lemma natDiv_mul_eq_zero_iff {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) (y : ZMod N) :
    ((N / p : ℕ) : ZMod N) * y = 0 ↔ (ZMod.cast y : ZMod p) = 0 := by
  rw [cast_eq_zero_iff_dvd_val]
  conv_lhs => rw [← ZMod.natCast_zmod_val y, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact nat_dvd_div_mul_iff (Nat.pos_of_ne_zero (NeZero.ne N)) hp.pos hpN

/-- The fibre sum of Fourier coefficients over `k + (N/p) i` vanishes. -/
lemma sum_fibre_dft_eq_zero (A : ZMod N → ℂ) {p : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (hA : ∀ x, (ZMod.cast x : ZMod p) = 0 → A x = 0) (k : ZMod N) :
    ∑ i ∈ range p, ∑ x : ZMod N, A x * e ((k + ((N / p : ℕ) : ZMod N) * ((i : ℕ) : ZMod N)) * x) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : (ZMod.cast x : ZMod p) = 0
  · simp [hA x hx]
  · set z := e (((N / p : ℕ) : ZMod N) * x) with hz
    have hsplit : ∀ i : ℕ, e ((k + ((N / p : ℕ) : ZMod N) * ((i : ℕ) : ZMod N)) * x) = e (k * x) * z ^ i := by
      intro i
      rw [hz, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
      congr 1
      rw [nsmul_eq_mul]; ring
    simp_rw [hsplit]
    rw [← Finset.mul_sum, ← Finset.mul_sum (s := range p) (f := fun i ↦ z ^ i)]
    have hz1 : z ≠ 1 := by
      rw [hz, Ne, e_eq_one_iff, natDiv_mul_eq_zero_iff hp hpN]
      exact hx
    have hzp : z ^ p = 1 := by
      rw [hz, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul,
        Nat.mul_div_cancel' hpN, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
    rw [geom_sum_eq hz1, hzp, sub_self, zero_div]; simp

/-- Hypotheses on `T`: primes dividing `N` exactly once. -/
def GoodPrimes (N : ℕ) (T : Finset ℕ) : Prop := ∀ p ∈ T, p.Prime ∧ p ∣ N ∧ ¬ p * p ∣ N

lemma nuT_lt {T : Finset ℕ} (hT : GoodPrimes N T) {p : ℕ} (hpT : p ∈ T) (k : ZMod N)
    (hpk : (ZMod.cast k : ZMod p) = 0) {i : ℕ} (hi0 : 0 < i) (hip : i < p) :
    nuT T (k + ((N / p : ℕ) : ZMod N) * ((i : ℕ) : ZMod N)) < nuT T k := by
  obtain ⟨hp, hpN, hsq⟩ := hT p hpT
  unfold nuT
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨p, Finset.mem_filter.2 ⟨hpT, hpk⟩, ?_⟩
    rw [Finset.mem_filter, ZMod.cast_add hpN, ZMod.cast_mul hpN, ZMod.cast_natCast hpN,
      ZMod.cast_natCast hpN, hpk, zero_add]
    rintro ⟨-, h⟩
    haveI : Fact p.Prime := ⟨hp⟩
    rcases mul_eq_zero.1 h with h | h
    · rw [ZMod.natCast_eq_zero_iff] at h
      apply hsq
      have := Nat.mul_dvd_mul_left p h
      rwa [Nat.mul_div_cancel' hpN] at this
    · rw [ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd hi0 h) (not_le.2 hip)
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    refine ⟨hq.1, ?_⟩
    obtain ⟨hqp', hqN, -⟩ := hT q hq.1
    have hq2 := hq.2
    rw [ZMod.cast_add hqN, ZMod.cast_mul hqN, ZMod.cast_natCast hqN, ZMod.cast_natCast hqN] at hq2
    by_cases hqp : q = p
    · subst hqp; exact hpk
    · have hq' : q ∣ N / p := by
        have hcop : Nat.Coprime q p := (Nat.coprime_primes hqp' hp).2 hqp
        exact hcop.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' hpN])
      rw [(ZMod.natCast_eq_zero_iff _ _).2 hq', zero_mul, add_zero] at hq2
      exact hq2

/-- All Fourier coefficients vanish once they vanish at frequencies prime to `T`. -/
lemma dft_eq_zero_of_cop {T : Finset ℕ} (hT : GoodPrimes N T) (A : ZMod N → ℂ)
    (hA : ∀ x, ¬ Cop T x → A x = 0)
    (hF : ∀ k : ZMod N, Cop T k → ∑ x, A x * e (k * x) = 0) (k : ZMod N) :
    ∑ x, A x * e (k * x) = 0 := by
  induction hn : nuT T k using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact hF k (cop_of_nuT_eq_zero (hn.trans h0))
    · obtain ⟨p, hp⟩ := Finset.card_pos.1 (hn ▸ hpos : 0 < nuT T k)
      rw [Finset.mem_filter] at hp
      obtain ⟨hpp, hpN, -⟩ := hT p hp.1
      have hA' : ∀ x, (ZMod.cast x : ZMod p) = 0 → A x = 0 :=
        fun x hx ↦ hA x (fun h ↦ h p hp.1 hx)
      have h := sum_fibre_dft_eq_zero A hpp hpN hA' k
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hpp.pos] at h
      have h2 : ∑ i ∈ Ico (0 + 1) p, ∑ x : ZMod N,
          A x * e ((k + ((N / p : ℕ) : ZMod N) * ((i : ℕ) : ZMod N)) * x) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_Ico] at hi
        exact ih _ (hn ▸ nuT_lt hT hp.1 k hp.2 (by omega) hi.2) _ rfl
      rw [h2, add_zero] at h
      simpa using h

/-- **DFT injectivity relative to `T`.** -/
theorem eq_zero_of_dft_cop {T : Finset ℕ} (hT : GoodPrimes N T) (A : ZMod N → ℂ)
    (hA : ∀ x, ¬ Cop T x → A x = 0)
    (hF : ∀ k : ZMod N, Cop T k → ∑ x, A x * e (k * x) = 0) : A = 0 := by
  have h : ZMod.dft A = ZMod.dft 0 := by
    ext k
    rw [ZMod.dft_apply, map_zero, Pi.zero_apply]
    have := dft_eq_zero_of_cop hT A hA hF (-k)
    rw [← this]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_eq_mul, mul_comm]; congr 2; ring
  exact ZMod.dft.injective h

end Theoreming.DFT
