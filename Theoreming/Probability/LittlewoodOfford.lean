import Mathlib

/-!
# Erdős's Littlewood–Offord bound

For signs `ε : ι → ℤˣ` and real weights `a` with `|a i| ≥ 1` on a nonempty set `I`, the number of
sign vectors with `∑ ε i a i` in a half-open interval of length `2` is at most `2^|ι| / √|I|`
(`Theoreming.LittlewoodOfford.lo_interval`). Mathematics: P. Erdős, "On a lemma of Littlewood and
Offord", Bull. AMS 51 (1945) 898–902, via Sperner's theorem (Mathlib's `IsAntichain.sperner`).
Also `choose_half_sq`: `C(M, ⌊M/2⌋)² · M ≤ 4^M`.

Origin: Left to Solve PR #8980 (Erdős 522, `number_real_roots`), by @koolkao, merged 27 Nov 2026;
extracted unchanged apart from the namespace.
-/

open Finset Real

noncomputable section

namespace Theoreming.LittlewoodOfford


/-- Signed sum. -/
def ssum {ι : Type*} [Fintype ι] (ε : ι → ℤˣ) (a : ι → ℝ) : ℝ := ∑ i, ((ε i : ℤ) : ℝ) * a i

lemma cb_sq (p : ℕ) : (Nat.centralBinom p : ℝ) ^ 2 * (2 * p + 1) ≤ 16 ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h := Nat.succ_mul_centralBinom_succ p
    have hc : (Nat.centralBinom (p + 1) : ℝ) = 2 * (2 * p + 1) * Nat.centralBinom p / (p + 1) := by
      rw [eq_div_iff (by positivity)]
      have : ((p + 1 : ℕ) : ℝ) * Nat.centralBinom (p + 1) = 2 * (2 * p + 1) * Nat.centralBinom p := by
        exact_mod_cast h
      push_cast at this; linarith
    rw [hc, div_pow, div_mul_eq_mul_div]
    have hp : (0 : ℝ) < ((p : ℝ) + 1) ^ 2 := by positivity
    rw [div_le_iff₀ hp]
    have key : (2 * (p : ℝ) + 1) * (2 * ((p : ℝ) + 1) + 1) ≤ 4 * ((p : ℝ) + 1) ^ 2 := by nlinarith
    have e1 : (2 * (2 * (p : ℝ) + 1) * (Nat.centralBinom p : ℝ)) ^ 2 * (2 * ((p : ℝ) + 1) + 1)
        = 4 * (((Nat.centralBinom p : ℝ)) ^ 2 * (2 * p + 1)) * ((2 * p + 1) * (2 * ((p : ℝ) + 1) + 1)) := by
      ring
    push_cast
    rw [e1]
    have := mul_le_mul ih key (by positivity) (by positivity)
    calc 4 * (((Nat.centralBinom p : ℝ)) ^ 2 * (2 * p + 1)) * ((2 * p + 1) * (2 * ((p : ℝ) + 1) + 1))
        = 4 * ((((Nat.centralBinom p : ℝ)) ^ 2 * (2 * p + 1)) * ((2 * p + 1) * (2 * ((p : ℝ) + 1) + 1))) := by ring
      _ ≤ 4 * (16 ^ p * (4 * ((p : ℝ) + 1) ^ 2)) := by linarith
      _ = 16 ^ (p + 1) * ((p : ℝ) + 1) ^ 2 := by rw [pow_succ]; ring

lemma choose_half_sq (M : ℕ) : ((M.choose (M / 2) : ℕ) : ℝ) ^ 2 * M ≤ 4 ^ M := by
  obtain ⟨p, rfl | rfl⟩ := Nat.even_or_odd' M
  · have h2 : 2 * p / 2 = p := by omega
    rw [h2, ← Nat.centralBinom_eq_two_mul_choose]
    have := cb_sq p
    have h16 : (4 : ℝ) ^ (2 * p) = 16 ^ p := by rw [pow_mul]; norm_num
    rw [h16]; push_cast
    have : (0 : ℝ) ≤ (Nat.centralBinom p : ℝ) ^ 2 := by positivity
    nlinarith
  · have h2 : (2 * p + 1) / 2 = p := by omega
    rw [h2]
    have hsum : Nat.centralBinom (p + 1) = 2 * (2 * p + 1).choose p := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (p + 1) = (2 * p + 1) + 1 by ring,
        Nat.choose_succ_succ, Nat.choose_symm_of_eq_add (show 2 * p + 1 = (p + 1) + p by omega)]
      ring
    have := cb_sq (p + 1)
    have hc : ((2 * p + 1).choose p : ℝ) = Nat.centralBinom (p + 1) / 2 := by
      rw [hsum]; push_cast; ring
    rw [hc]
    have h16 : (4 : ℝ) ^ (2 * p + 1) = 16 ^ (p + 1) / 4 := by
      rw [pow_succ, pow_mul, pow_succ]; ring
    rw [h16]; push_cast at this ⊢
    have : (0 : ℝ) ≤ (Nat.centralBinom (p + 1) : ℝ) ^ 2 := by positivity
    nlinarith

/-- The antichain step: with the outside signs fixed, the inside sign patterns giving a sum in
`[t, t + 2)` form an antichain. -/
lemma lo_fiber {κ : Type*} [Fintype κ] [DecidableEq κ] (a : κ → ℝ) (ha : ∀ i, 1 ≤ |a i|)
    (c t : ℝ) :
    ((univ.filter fun ε : κ → ℤˣ => t ≤ c + ssum ε a ∧ c + ssum ε a < t + 2).card)
      ≤ (Fintype.card κ).choose (Fintype.card κ / 2) := by
  classical
  -- sign of each weight
  set s : κ → ℤˣ := fun i => if 0 ≤ a i then 1 else -1 with hs
  have hsa : ∀ i, ((s i : ℤ) : ℝ) * a i = |a i| := by
    intro i; simp only [hs]; split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (not_le.mp h)]
  set T : (κ → ℤˣ) → Finset κ := fun ε => univ.filter fun i => ε i = s i with hT
  have hval : ∀ (ε : κ → ℤˣ) i, ε i = s i ∨ ε i = -s i := by
    intro ε i
    rcases Int.units_eq_one_or (ε i) with h | h <;> rcases Int.units_eq_one_or (s i) with h' | h' <;>
      simp [h, h']
  have hTinj : Function.Injective T := by
    intro ε ε' h
    funext i
    have hi := congrArg (fun F => i ∈ F) h
    simp only [hT, mem_filter, mem_univ, true_and, eq_iff_iff] at hi
    rcases hval ε i with h1 | h1 <;> rcases hval ε' i with h2 | h2
    · rw [h1, h2]
    · exfalso; have := hi.mp h1; rw [this] at h2
      exact absurd h2 (by rcases Int.units_eq_one_or (s i) with h | h <;> simp [h])
    · exfalso; have := hi.mpr h2; rw [this] at h1
      exact absurd h1 (by rcases Int.units_eq_one_or (s i) with h | h <;> simp [h])
    · rw [h1, h2]
  -- sum formula: ssum ε a = 2 ∑_{T ε} |a| - ∑ |a|
  have hsum : ∀ ε : κ → ℤˣ, ssum ε a = 2 * ∑ i ∈ T ε, |a i| - ∑ i, |a i| := by
    intro ε
    unfold ssum
    have : ∀ i, ((ε i : ℤ) : ℝ) * a i = 2 * (if ε i = s i then |a i| else 0) - |a i| := by
      intro i
      rcases hval ε i with h | h
      · rw [if_pos h, h, hsa]; ring
      · rw [if_neg (by rw [h]; rcases Int.units_eq_one_or (s i) with h' | h' <;> simp [h']), h]
        push_cast; rw [neg_mul, hsa]; ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  set F := univ.filter fun ε : κ → ℤˣ => t ≤ c + ssum ε a ∧ c + ssum ε a < t + 2 with hF
  have hanti : IsAntichain (· ⊆ ·) (SetLike.coe (F.image T)) := by
    intro A hA B hB hAB hsub
    simp only [coe_image, Set.mem_image, mem_coe] at hA hB
    obtain ⟨ε, hε, rfl⟩ := hA
    obtain ⟨ε', hε', rfl⟩ := hB
    have hne : T ε ⊂ T ε' := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hAB⟩
    obtain ⟨j, hj', hj⟩ := Finset.exists_of_ssubset hne
    have hdiff : ∑ i ∈ T ε', |a i| - ∑ i ∈ T ε, |a i| ≥ 1 := by
      rw [← Finset.sum_sdiff hsub]
      have : |a j| ≤ ∑ i ∈ T ε' \ T ε, |a i| :=
        Finset.single_le_sum (f := fun i => |a i|) (fun i _ => abs_nonneg _)
          (Finset.mem_sdiff.mpr ⟨hj', hj⟩)
      linarith [ha j]
    simp only [hF, mem_filter, mem_univ, true_and] at hε hε'
    rw [hsum] at hε hε'
    linarith [hε.1, hε'.2]
  have := hanti.sperner
  rwa [Finset.card_image_of_injective _ hTinj] at this

/-- **Erdős's Littlewood–Offord bound.** -/
theorem lo_interval {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (I : Finset ι)
    (hI : ∀ i ∈ I, 1 ≤ |a i|) (hIne : I.Nonempty) (t : ℝ) :
    ((univ.filter fun ε : ι → ℤˣ => t ≤ ssum ε a ∧ ssum ε a < t + 2).card : ℝ)
      ≤ 2 ^ Fintype.card ι / √(I.card) := by
  classical
  set p : ι → Prop := fun i => i ∈ I
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => ℤˣ)
  let κ := {i // p i}
  let ν := {i // ¬ p i}
  have hsplit : ∀ ε : ι → ℤˣ, ssum ε a = (∑ j : ν, (((e ε).2 j : ℤ) : ℝ) * a j)
      + ssum (e ε).1 (fun i : κ => a i) := by
    intro ε
    unfold ssum
    rw [add_comm]
    convert (Fintype.sum_subtype_add_sum_subtype p (fun i => ((ε i : ℤ) : ℝ) * a i)).symm <;> rfl
  -- count via the equivalence
  have hcount : ((univ.filter fun ε : ι → ℤˣ => t ≤ ssum ε a ∧ ssum ε a < t + 2).card : ℝ)
      = ∑ o : ν → ℤˣ, ((univ.filter fun ε : κ → ℤˣ =>
          t ≤ (∑ j : ν, ((o j : ℤ) : ℝ) * a j) + ssum ε (fun i : κ => a i) ∧
          (∑ j : ν, ((o j : ℤ) : ℝ) * a j) + ssum ε (fun i : κ => a i) < t + 2).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl (fun ε _ => ?_)
    simp only [hsplit, Equiv.apply_symm_apply]
  have hfib : ∀ o : ν → ℤˣ, ((univ.filter fun ε : κ → ℤˣ =>
          t ≤ (∑ j : ν, ((o j : ℤ) : ℝ) * a j) + ssum ε (fun i : κ => a i) ∧
          (∑ j : ν, ((o j : ℤ) : ℝ) * a j) + ssum ε (fun i : κ => a i) < t + 2).card : ℝ)
        ≤ (Fintype.card κ).choose (Fintype.card κ / 2) := by
    intro o
    exact_mod_cast lo_fiber (fun i : κ => a i) (fun i => hI i i.2) _ t
  have hκ : Fintype.card κ = I.card := by
    simp only [κ, p]; exact Fintype.card_coe I
  have hν : Fintype.card (ν → ℤˣ) * 2 ^ I.card = 2 ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_units_int, ← hκ, ← pow_add]
    congr 1
    rw [add_comm, Fintype.card_subtype_compl]
    have := Fintype.card_subtype_le p
    show Fintype.card {x // p x} + _ = _
    omega
  rw [hcount]
  have hM : (0 : ℝ) < I.card := by exact_mod_cast hIne.card_pos
  calc _ ≤ ∑ _o : ν → ℤˣ, (((Fintype.card κ).choose (Fintype.card κ / 2) : ℕ) : ℝ) :=
        Finset.sum_le_sum (fun o _ => hfib o)
    _ = Fintype.card (ν → ℤˣ) * ((I.card.choose (I.card / 2) : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hκ]
    _ ≤ 2 ^ Fintype.card ι / √(I.card) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hM)]
        have h1 := choose_half_sq I.card
        have hsq : ((I.card.choose (I.card / 2) : ℕ) : ℝ) * √(I.card) ≤ 2 ^ I.card := by
          have h0 : 0 ≤ ((I.card.choose (I.card / 2) : ℕ) : ℝ) * √(I.card) := by positivity
          have : (((I.card.choose (I.card / 2) : ℕ) : ℝ) * √(I.card)) ^ 2 ≤ (2 ^ I.card) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hM.le, ← pow_mul, mul_comm I.card 2, pow_mul]; norm_num
            linarith
          exact (pow_le_pow_iff_left₀ h0 (by positivity) (by norm_num)).mp this
        have hν' : (Fintype.card (ν → ℤˣ) : ℝ) * 2 ^ I.card = 2 ^ Fintype.card ι := by
          exact_mod_cast hν
        calc (Fintype.card (ν → ℤˣ) : ℝ) * ((I.card.choose (I.card / 2) : ℕ) : ℝ) * √(I.card)
            = (Fintype.card (ν → ℤˣ) : ℝ) * (((I.card.choose (I.card / 2) : ℕ) : ℝ) * √(I.card)) := by ring
          _ ≤ (Fintype.card (ν → ℤˣ) : ℝ) * 2 ^ I.card := by gcongr
          _ = _ := hν'


end Theoreming.LittlewoodOfford

end
