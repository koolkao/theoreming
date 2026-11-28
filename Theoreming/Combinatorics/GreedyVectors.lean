import Mathlib

/-!
# The anticore lies in the convex hull of the greedy (marginal) vectors

For any set function `v : Finset ι → ℚ` (no submodularity needed), a vector `x` supported on `R`
with `x(U) ≤ v(F ∪ U) - v(F)` for all `U ⊆ R` and equality for `U = R` (`Adm v F R x`) is a
rational convex combination of the greedy vectors `greedy v F L`, `L` an ordering of `R`
(`Theoreming.GreedyVectors.weber`). Constructive induction on `|R|`: split at a proper tight set, or
perturb along `e_i - e_j` until a proper set becomes tight.

Mathematics: R. J. Weber, "Probabilistic values for games" (1988), Lemma 4; related to Edmonds
(1970) and Shapley (1971). The Lean proof is ours.

Origin: koolkao/gillibert-fair-traversal-abelian (`FTAbelian.lean`, section `Weber`; v1.0.0, DOI
10.5281/zenodo.24605478), by Ming-Chih Kao; extracted unchanged apart from the namespace.
-/

open Finset Pointwise

namespace Theoreming.GreedyVectors

section Weber
variable {ι : Type*} [DecidableEq ι] (v : Finset ι → ℚ)

/-- Greedy (marginal) vector of `v` along the ordering `L`, starting from the placed set `F`. -/
def greedy : Finset ι → List ι → ι → ℚ
  | _, [] => 0
  | F, a :: L => Pi.single a (v (insert a F) - v F) + greedy (insert a F) L

@[simp] lemma greedy_nil (F : Finset ι) : greedy v F [] = 0 := rfl

lemma greedy_cons (F : Finset ι) (a : ι) (L : List ι) :
    greedy v F (a :: L) = Pi.single a (v (insert a F) - v F) + greedy v (insert a F) L := rfl

lemma greedy_append (F : Finset ι) (L₁ L₂ : List ι) :
    greedy v F (L₁ ++ L₂) = greedy v F L₁ + greedy v (F ∪ L₁.toFinset) L₂ := by
  induction L₁ generalizing F with
  | nil => simp
  | cons a L ih =>
    rw [List.cons_append, greedy_cons, greedy_cons, ih, add_assoc,
      show insert a F ∪ L.toFinset = F ∪ (a :: L).toFinset by
        ext; simp only [mem_union, mem_insert, List.toFinset_cons]; tauto]

/-- The greedy vectors of orderings of `R` (relative to `F`). -/
def Gset (F R : Finset ι) : Set (ι → ℚ) :=
  {y | ∃ L : List ι, L.Nodup ∧ L.toFinset = R ∧ y = greedy v F L}

/-- `x` lies in the anticore of the contracted game on `R`. -/
def Adm (F R : Finset ι) (x : ι → ℚ) : Prop :=
  (∀ j, j ∉ R → x j = 0) ∧ (∀ U ⊆ R, ∑ j ∈ U, x j ≤ v (F ∪ U) - v F) ∧
    ∑ j ∈ R, x j = v (F ∪ R) - v F

lemma split_step (R : Finset ι)
    (IH : ∀ R' : Finset ι, R'.card < R.card → ∀ F x, Adm v F R' x → x ∈ convexHull ℚ (Gset v F R'))
    (F : Finset ι) (x : ι → ℚ) (hx : Adm v F R x) (U : Finset ι) (hU : U ⊆ R) (hU0 : U.Nonempty)
    (hUR : U ≠ R) (ht : ∑ j ∈ U, x j = v (F ∪ U) - v F) :
    x ∈ convexHull ℚ (Gset v F R) := by
  obtain ⟨hsupp, hle, heq⟩ := hx
  set x₁ : ι → ℚ := fun j => if j ∈ U then x j else 0 with hx₁
  set x₂ : ι → ℚ := fun j => if j ∈ U then 0 else x j with hx₂
  have hsplit : x = x₁ + x₂ := by
    funext j; simp only [Pi.add_apply, hx₁, hx₂]; split_ifs <;> simp
  have hs₁ : ∀ W ⊆ U, ∑ j ∈ W, x₁ j = ∑ j ∈ W, x j := fun W hW =>
    sum_congr rfl fun j hj => by simp [hx₁, hW hj]
  have hs₂ : ∀ W, Disjoint W U → ∑ j ∈ W, x₂ j = ∑ j ∈ W, x j := fun W hW =>
    sum_congr rfl fun j hj => by simp [hx₂, Finset.disjoint_left.1 hW hj]
  have hA₁ : Adm v F U x₁ := by
    refine ⟨fun j hj => by simp [hx₁, hj], fun W hW => ?_, ?_⟩
    · rw [hs₁ W hW]; exact hle W (hW.trans hU)
    · rw [hs₁ U le_rfl, ht]
  have hA₂ : Adm v (F ∪ U) (R \ U) x₂ := by
    refine ⟨fun j hj => ?_, fun W hW => ?_, ?_⟩
    · by_cases hjU : j ∈ U
      · simp [hx₂, hjU]
      · simp only [hx₂, hjU, if_false]
        exact hsupp j (fun hjR => hj (mem_sdiff.2 ⟨hjR, hjU⟩))
    · have hWU : Disjoint W U := disjoint_of_subset_left hW sdiff_disjoint
      rw [hs₂ W hWU]
      have h1 := hle (U ∪ W) (union_subset hU (hW.trans sdiff_subset))
      rw [sum_union hWU.symm, ht, ← union_assoc] at h1
      linarith
    · have hWU : Disjoint (R \ U) U := sdiff_disjoint
      rw [hs₂ _ hWU]
      have h1 := heq
      rw [← union_sdiff_of_subset hU, sum_union hWU.symm, ht, ← union_assoc] at h1
      linarith
  have hc₁ : U.card < R.card := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hU, hUR⟩)
  have hc₂ : (R \ U).card < R.card := by
    rw [card_sdiff_of_subset hU]
    have := hU0.card_pos
    have := card_le_card hU
    omega
  have h₁ := IH U hc₁ F x₁ hA₁
  have h₂ := IH (R \ U) hc₂ (F ∪ U) x₂ hA₂
  have hmem : x ∈ convexHull ℚ (Gset v F U + Gset v (F ∪ U) (R \ U)) := by
    rw [convexHull_add, hsplit]; exact Set.add_mem_add h₁ h₂
  refine convexHull_mono ?_ hmem
  rintro y ⟨y₁, ⟨L₁, hn₁, hL₁, rfl⟩, y₂, ⟨L₂, hn₂, hL₂, rfl⟩, rfl⟩
  refine ⟨L₁ ++ L₂, ?_, ?_, ?_⟩
  · refine List.nodup_append.2 ⟨hn₁, hn₂, ?_⟩
    intro a ha b hb hab
    subst hab
    have h1 : a ∈ U := by rw [← hL₁]; exact List.mem_toFinset.2 ha
    have h2 : a ∈ R \ U := by rw [← hL₂]; exact List.mem_toFinset.2 hb
    exact (mem_sdiff.1 h2).2 h1
  · rw [List.toFinset_append, hL₁, hL₂, union_sdiff_of_subset hU]
  · rw [greedy_append, hL₁]

/-- slack of a set -/
def slack (F : Finset ι) (x : ι → ℚ) (U : Finset ι) : ℚ := v (F ∪ U) - v F - ∑ j ∈ U, x j

/-- `e_i - e_j` -/
def dlt (i j : ι) : ι → ℚ := fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)

lemma sum_dlt (i j : ι) (U : Finset ι) :
    ∑ k ∈ U, dlt i j k = (if i ∈ U then 1 else 0) - (if j ∈ U then 1 else 0) := by
  simp [dlt, sum_sub_distrib, sum_ite_eq']

lemma perturb (R : Finset ι)
    (IH : ∀ R' : Finset ι, R'.card < R.card → ∀ F x, Adm v F R' x → x ∈ convexHull ℚ (Gset v F R'))
    (F : Finset ι) (x : ι → ℚ) (hx : Adm v F R x)
    (hnt : ∀ U ⊆ R, U.Nonempty → U ≠ R → ∑ j ∈ U, x j < v (F ∪ U) - v F)
    (i j : ι) (hi : i ∈ R) (hj : j ∈ R) (hij : i ≠ j) :
    ∃ ε : ℚ, 0 < ε ∧ x + ε • dlt i j ∈ convexHull ℚ (Gset v F R) := by
  obtain ⟨hsupp, hle, heq⟩ := hx
  set P := R.powerset.filter (fun U => i ∈ U ∧ j ∉ U) with hP
  have hPne : (P.image (slack v F x)).Nonempty := by
    refine (Finset.Nonempty.image ⟨{i}, ?_⟩ _)
    simp [hP, hi, Ne.symm hij]
  set ε := (P.image (slack v F x)).min' hPne with hε
  obtain ⟨U₀, hU₀P, hU₀ε⟩ := Finset.mem_image.1 (min'_mem _ hPne)
  have hU₀ : U₀ ⊆ R ∧ i ∈ U₀ ∧ j ∉ U₀ := by
    simp only [hP, mem_filter, mem_powerset] at hU₀P; exact ⟨hU₀P.1, hU₀P.2⟩
  have hεle : ∀ U ∈ P, ε ≤ slack v F x U := fun U hU =>
    min'_le _ _ (mem_image_of_mem _ hU)
  have hpos : ∀ U ∈ P, 0 < slack v F x U := by
    intro U hU
    simp only [hP, mem_filter, mem_powerset] at hU
    have := hnt U hU.1 ⟨i, hU.2.1⟩ (fun h => hU.2.2 (h ▸ hj))
    simp only [slack]; linarith
  have hεpos : 0 < ε := by
    have h := hpos U₀ hU₀P; rw [hU₀ε] at h; exact h
  refine ⟨ε, hεpos, ?_⟩
  set x' := x + ε • dlt i j with hx'
  have hsum' : ∀ U : Finset ι, ∑ k ∈ U, x' k =
      ∑ k ∈ U, x k + ε * ((if i ∈ U then 1 else 0) - (if j ∈ U then 1 else 0)) := by
    intro U
    simp only [hx', Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, sum_dlt]
  have hA' : Adm v F R x' := by
    refine ⟨fun k hk => ?_, fun U hU => ?_, ?_⟩
    · simp only [hx', Pi.add_apply, Pi.smul_apply, smul_eq_mul, dlt, hsupp k hk]
      have h1 : k ≠ i := fun h => hk (h ▸ hi)
      have h2 : k ≠ j := fun h => hk (h ▸ hj)
      simp [h1, h2]
    · rw [hsum']
      by_cases h1 : i ∈ U
      · by_cases h2 : j ∈ U
        · simp only [h1, h2, if_true, sub_self, mul_zero, add_zero]; exact hle U hU
        · have : U ∈ P := by simp [hP, hU, h1, h2]
          have := hεle U this
          simp only [slack] at this
          simp only [h1, h2, if_true, if_false, sub_zero, mul_one]; linarith
      · by_cases h2 : j ∈ U
        · simp only [h1, h2, if_true, if_false, zero_sub, mul_neg, mul_one]
          linarith [hle U hU]
        · simp only [h1, h2, if_false, sub_self, mul_zero, add_zero]; exact hle U hU
    · rw [hsum']; simp [hi, hj, heq]
  apply split_step v R IH F x' hA' U₀ hU₀.1 ⟨i, hU₀.2.1⟩ (fun h => hU₀.2.2 (h ▸ hj))
  rw [hsum']
  have : slack v F x U₀ = ε := hU₀ε
  simp only [slack] at this
  simp only [hU₀.2.1, hU₀.2.2, if_true, if_false, sub_zero, mul_one]
  linarith

theorem weber : ∀ (n : ℕ) (R : Finset ι), R.card = n → ∀ (F : Finset ι) (x : ι → ℚ),
    Adm v F R x → x ∈ convexHull ℚ (Gset v F R) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro R hR F x hx
  have IH : ∀ R' : Finset ι, R'.card < R.card → ∀ F x, Adm v F R' x →
      x ∈ convexHull ℚ (Gset v F R') := fun R' h F x hx => ihn R'.card (hR ▸ h) R' rfl F x hx
  rcases Nat.lt_or_ge R.card 2 with hlt | hge
  · -- |R| ≤ 1
    apply subset_convexHull
    rcases Nat.lt_or_ge R.card 1 with h0 | h1
    · have hR0 : R = ∅ := card_eq_zero.1 (by omega : R.card = 0)
      refine ⟨[], List.nodup_nil, by simp [hR0], ?_⟩
      funext k; simp [hx.1 k (by simp [hR0])]
    · obtain ⟨a, ha⟩ := card_eq_one.1 (by omega : R.card = 1)
      refine ⟨[a], List.nodup_singleton a, by simp [ha], ?_⟩
      have h3 := hx.2.2
      simp only [ha, sum_singleton] at h3
      funext k
      simp only [greedy_cons, greedy_nil, add_zero]
      by_cases hk : k = a
      · subst hk; simp [h3, union_comm, ← insert_eq]
      · simp [Pi.single_apply, hk, hx.1 k (by simp [ha, hk])]
  · by_cases hT : ∃ U ⊆ R, U.Nonempty ∧ U ≠ R ∧ ∑ j ∈ U, x j = v (F ∪ U) - v F
    · obtain ⟨U, hU, hU0, hUR, ht⟩ := hT
      exact split_step v R IH F x hx U hU hU0 hUR ht
    · push Not at hT
      have hnt : ∀ U ⊆ R, U.Nonempty → U ≠ R → ∑ j ∈ U, x j < v (F ∪ U) - v F :=
        fun U hU h0 h1 => lt_of_le_of_ne (hx.2.1 U hU) (hT U hU h0 h1)
      obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (by omega : 1 < R.card)
      obtain ⟨ε₁, hε₁, h₁⟩ := perturb v R IH F x hx hnt i j hi hj hij
      obtain ⟨ε₂, hε₂, h₂⟩ := perturb v R IH F x hx hnt j i hj hi hij.symm
      have hconv := convex_convexHull ℚ (Gset v F R) h₁ h₂
        (div_nonneg hε₂.le (by linarith) : 0 ≤ ε₂ / (ε₁ + ε₂))
        (div_nonneg hε₁.le (by linarith) : 0 ≤ ε₁ / (ε₁ + ε₂))
        (by field_simp; ring)
      convert hconv using 1
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dlt]
      field_simp
      split_ifs <;> ring

end Weber

end Theoreming.GreedyVectors
