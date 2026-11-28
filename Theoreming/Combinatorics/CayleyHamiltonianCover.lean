import Mathlib

/-!
# Uniform covers of Cayley graphs by Hamiltonian paths

Paths in a Cayley graph of a group `Γ` are a start vertex and a list of steps (right
multiplications; `verts`, `rev`, paired step counts `pc d ds = #d + #d⁻¹`). For a finite group and
the Cayley graph `x ~ y ↔ x⁻¹ y ∈ S`:
* `sum_count_edgesL`: an edge `{u, u s}` lies on exactly `pc s ds` of the `|Γ|` left translates of
  the path with steps `ds` (translation counting);
* `assemble`: if a rational convex combination `x` of the paired-count vectors of Hamiltonian paths
  from `1` has `x s + x s⁻¹ = C > 0` for every `s ∈ S`, then some finite family of Hamiltonian paths
  covers every edge of `G` exactly `k > 0` times (clearing denominators and taking all left
  translates);
* `all_of_connected`: induction along a connected Cayley graph.

Origin: koolkao/gillibert-fair-traversal-abelian (`FTDihedral.lean`, sections `Paths` and `Graph`;
v1.3.0, DOI 10.5281/zenodo.24614389), by Ming-Chih Kao; extracted unchanged apart from the namespace.
-/

open Finset

namespace Theoreming.CayleyCover

/-! ## Paths as step lists in an arbitrary group -/

section Paths
variable {Γ : Type} [Group Γ] [DecidableEq Γ]

/-- vertices of the path starting at `x` with steps `ds` (right multiplications) -/
def verts : Γ → List Γ → List Γ
  | x, [] => [x]
  | x, d :: ds => x :: verts (x * d) ds

@[simp] lemma verts_nil (x : Γ) : verts x [] = [x] := rfl
@[simp] lemma verts_cons (x d : Γ) (ds : List Γ) : verts x (d :: ds) = x :: verts (x * d) ds := rfl

lemma verts_mul (g x : Γ) (ds : List Γ) : verts (g * x) ds = (verts x ds).map (g * ·) := by
  induction ds generalizing x with
  | nil => simp
  | cons d ds ih => simp only [verts_cons, List.map_cons, mul_assoc, ih]

lemma verts_eq (x : Γ) (ds : List Γ) : verts x ds = (verts 1 ds).map (x * ·) := by
  simpa using verts_mul x 1 ds

lemma verts_append (x c : Γ) (ds₁ ds₂ : List Γ) :
    verts x (ds₁ ++ c :: ds₂) = verts x ds₁ ++ verts (x * ds₁.prod * c) ds₂ := by
  induction ds₁ generalizing x with
  | nil => simp
  | cons d ds ih => simp [ih, mul_assoc]

lemma length_verts (x : Γ) (ds : List Γ) : (verts x ds).length = ds.length + 1 := by
  induction ds generalizing x with
  | nil => simp
  | cons d ds ih => simp [ih]

lemma mem_verts_self (x : Γ) (ds : List Γ) : x ∈ verts x ds := by
  cases ds <;> simp

/-- reversed step list -/
def rev (ds : List Γ) : List Γ := (ds.map (·⁻¹)).reverse

lemma rev_cons (d : Γ) (ds : List Γ) : rev (d :: ds) = rev ds ++ [d⁻¹] := by simp [rev]

lemma prod_rev (ds : List Γ) : (rev ds).prod = ds.prod⁻¹ := by
  rw [rev, List.prod_inv_reverse]

lemma verts_rev (x : Γ) (ds : List Γ) : verts (x * ds.prod) (rev ds) = (verts x ds).reverse := by
  induction ds generalizing x with
  | nil => simp [rev]
  | cons d ds ih =>
    rw [rev_cons, show (rev ds ++ [d⁻¹]) = rev ds ++ d⁻¹ :: [] from rfl, verts_append, verts_nil,
      List.prod_cons, ← mul_assoc, ih, prod_rev, verts_cons, List.reverse_cons]
    congr 2
    group

lemma mem_rev {S : Finset Γ} (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (ds : List Γ) (h : ∀ d ∈ ds, d ∈ S) :
    ∀ d ∈ rev ds, d ∈ S := by
  intro d hd
  simp only [rev, List.mem_reverse, List.mem_map] at hd
  obtain ⟨y, hy, rfl⟩ := hd
  exact hinv y (h y hy)

/-- paired step count -/
def pc (d : Γ) (ds : List Γ) : ℕ := ds.count d + ds.count d⁻¹

lemma count_rev (d : Γ) (ds : List Γ) : (rev ds).count d = ds.count d⁻¹ := by
  rw [rev, List.count_reverse]
  have := List.count_map_of_injective ds (fun x : Γ => x⁻¹) inv_injective d⁻¹
  simpa using this

lemma pc_rev (d : Γ) (ds : List Γ) : pc d (rev ds) = pc d ds := by
  simp [pc, count_rev, add_comm]

lemma pc_append (d c : Γ) (l₁ l₂ : List Γ) :
    pc d (l₁ ++ c :: l₂) = pc d l₁ + pc d l₂ + pc d [c] := by
  simp only [pc, List.count_append, List.count_cons, List.count_nil]
  omega

lemma pc_inv (d c : Γ) : pc d [c⁻¹] = pc d [c] := by
  have e1 : c⁻¹ = d ↔ c = d⁻¹ := inv_eq_iff_eq_inv
  have e2 : c⁻¹ = d⁻¹ ↔ c = d := inv_inj
  simp only [pc, List.count_cons, List.count_nil, beq_iff_eq, e1, e2]
  split_ifs <;> omega

lemma pc_nil (d : Γ) : pc d [] = 0 := rfl

end Paths

/-! ## Cayley graphs of finite groups: walks, translation counting, assembly -/

section Graph
variable {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]
  (S : Finset Γ) (G : SimpleGraph Γ) (hG : ∀ x y, G.Adj x y ↔ x⁻¹ * y ∈ S)

include hG in
lemma inv_mem_of : ∀ s ∈ S, s⁻¹ ∈ S := by
  intro s hs
  have h1 : G.Adj 1 s := (hG 1 s).2 (by simpa using hs)
  simpa using (hG s 1).1 h1.symm

include hG in
lemma one_not_mem_of : (1 : Γ) ∉ S := by
  intro h
  exact G.irrefl ((hG 1 1).2 (by simpa using h))

/-- the walk with start `x` and steps `ds` -/
def walkOf : (x : Γ) → (ds : List Γ) → (∀ d ∈ ds, d ∈ S) → Σ y, G.Walk x y
  | x, [], _ => ⟨x, SimpleGraph.Walk.nil⟩
  | x, d :: ds, h =>
    ⟨(walkOf (x * d) ds (fun y hy => h y (List.mem_cons_of_mem d hy))).1,
      SimpleGraph.Walk.cons ((hG x (x * d)).2 (by simpa using h d (by simp)))
        (walkOf (x * d) ds (fun y hy => h y (List.mem_cons_of_mem d hy))).2⟩

/-- edges of that walk -/
def edgesL : Γ → List Γ → List (Sym2 Γ)
  | _, [] => []
  | x, d :: ds => s(x, x * d) :: edgesL (x * d) ds

lemma walkOf_support (x : Γ) (ds : List Γ) (h : ∀ d ∈ ds, d ∈ S) :
    (walkOf S G hG x ds h).2.support = verts x ds := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih => simp [walkOf, ih]

lemma walkOf_edges (x : Γ) (ds : List Γ) (h : ∀ d ∈ ds, d ∈ S) :
    (walkOf S G hG x ds h).2.edges = edgesL x ds := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih => simp [walkOf, edgesL, ih]

omit [Fintype Γ] in
lemma ind_sym2 (u s d c : Γ) (hs : s ≠ 1) :
    (if s(c, c * d) = s(u, u * s) then 1 else 0 : ℕ) =
      (if c = u ∧ d = s then 1 else 0) + (if c = u * s ∧ d = s⁻¹ then 1 else 0) := by
  by_cases h1 : c = u ∧ d = s
  · have h2 : ¬ (c = u * s ∧ d = s⁻¹) := by
      rintro ⟨h3, -⟩
      apply hs
      have h4 : u = u * s := h1.1 ▸ h3
      simpa using h4
    rw [if_pos h1, if_neg h2, if_pos (by rw [h1.1, h1.2])]
  · by_cases h2 : c = u * s ∧ d = s⁻¹
    · rw [if_neg h1, if_pos h2, if_pos]
      rw [h2.1, h2.2, mul_inv_cancel_right, Sym2.eq_swap]
    · rw [if_neg h1, if_neg h2, if_neg]
      rw [Sym2.eq_iff]
      rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
      · apply h1
        refine ⟨h3, ?_⟩
        rw [h3] at h4
        exact mul_left_cancel h4
      · apply h2
        refine ⟨h3, ?_⟩
        rw [h3, mul_assoc] at h4
        have h5 : s * d = 1 := by simpa using h4
        exact eq_inv_of_mul_eq_one_right h5

omit [DecidableEq Γ] in
lemma sum_count_edgesL [DecidableEq Γ] (u s : Γ) (hs : s ≠ 1) (ds : List Γ) :
    ∑ c : Γ, (edgesL c ds).count s(u, u * s) = pc s ds := by
  induction ds with
  | nil => simp [edgesL, pc]
  | cons d ds ih =>
    have h1 : ∑ c : Γ, (edgesL (c * d) ds).count s(u, u * s) =
        ∑ c : Γ, (edgesL c ds).count s(u, u * s) :=
      Fintype.sum_equiv (Equiv.mulRight d) (fun c => (edgesL (c * d) ds).count s(u, u * s))
        (fun c => (edgesL c ds).count s(u, u * s)) (fun c => rfl)
    have h2 : ∑ c : Γ, (if s(c, c * d) = s(u, u * s) then 1 else 0 : ℕ) =
        (if d = s then 1 else 0) + (if d = s⁻¹ then 1 else 0) := by
      rw [Finset.sum_congr rfl (fun c _ => ind_sym2 u s d c hs), Finset.sum_add_distrib]
      congr 1
      · by_cases hd : d = s <;> simp [hd]
      · by_cases hd : d = s⁻¹ <;> simp [hd]
    simp only [edgesL, List.count_cons, beq_iff_eq, Finset.sum_add_distrib, h1, ih, h2]
    simp only [pc, List.count_cons, beq_iff_eq]
    omega

/-- step lists of Hamiltonian paths from `1` with labels in `S` whose paired counts realise `γ` -/
def Real : Set (Γ → ℚ) :=
  {γ | ∃ ds : List Γ, (∀ d ∈ ds, d ∈ S) ∧ (verts 1 ds).Nodup ∧ (∀ g, g ∈ verts 1 ds) ∧
    ∀ d ∈ S, (pc d ds : ℚ) = γ d + γ d⁻¹}

include hG in
/-- **Assembly.** A rational convex combination of realisable vectors whose paired values are a
positive constant on `S` gives the Fair Traversal conclusion. -/
theorem assemble (x : Γ → ℚ) (hx : x ∈ convexHull ℚ (Real S)) (C : ℚ) (hC : 0 < C)
    (hxs : ∀ s ∈ S, x s + x s⁻¹ = C) (s0 : Γ) (hs0 : s0 ∈ S) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
      ∃ (a b : Fin r → Γ) (P : ∀ i, G.Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k := by
  classical
  obtain ⟨ι, hιf, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hx
  have hz' : ∀ i, ∃ ds : List Γ, (∀ d ∈ ds, d ∈ S) ∧ (verts 1 ds).Nodup ∧
      (∀ g, g ∈ verts 1 ds) ∧ ∀ d ∈ S, (pc d ds : ℚ) = z i d + z i d⁻¹ := hz
  choose ds hdsS hdsN hdsA hdsC using hz'
  -- clear denominators
  set D : ℕ := ∏ i, (w i).den with hD
  have hDpos : 0 < D := Finset.prod_pos (fun i _ => (w i).den_pos)
  set m : ι → ℕ := fun i => D / (w i).den * (w i).num.toNat with hmdef
  have hm : ∀ i, (m i : ℚ) = D * w i := by
    intro i
    have hdvd : (w i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hnum : (0 : ℤ) ≤ (w i).num := Rat.num_nonneg.2 (hw0 i)
    have h1 : ((w i).num.toNat : ℚ) = ((w i).num : ℚ) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℚ) (Int.toNat_of_nonneg hnum)
    have hden : ((w i).den : ℚ) ≠ 0 := by exact_mod_cast (w i).den_ne_zero
    simp only [hmdef]
    rw [Nat.cast_mul, Nat.cast_div hdvd hden, h1]
    conv_rhs => rw [← Rat.num_div_den (w i)]
    field_simp
  let J := Σ i : ι, Fin (m i) × Γ
  let eqv := Fintype.equivFin J
  let W : (j : J) → Σ b, G.Walk j.2.2 b := fun j => walkOf S G hG j.2.2 (ds j.1) (hdsS j.1)
  have hWsupp : ∀ j, (W j).2.support = (verts 1 (ds j.1)).map (j.2.2 * ·) := by
    intro j; simp only [W]; rw [walkOf_support, verts_eq]
  have hWnd : ∀ j, (W j).2.support.Nodup := by
    intro j; rw [hWsupp]; exact (hdsN j.1).map (mul_right_injective _)
  have hWham : ∀ j, (W j).2.IsHamiltonian := by
    intro j g
    apply List.count_eq_one_of_mem (hWnd j)
    rw [hWsupp, List.mem_map]
    exact ⟨j.2.2⁻¹ * g, hdsA _ _, by group⟩
  have hWend : ∀ j e, (if e ∈ (W j).2.edges then 1 else 0 : ℕ) =
      (edgesL j.2.2 (ds j.1)).count e := by
    intro j e
    have hnd := (SimpleGraph.Walk.IsPath.mk' (hWnd j)).isTrail.edges_nodup
    have hWe : (W j).2.edges = edgesL j.2.2 (ds j.1) := walkOf_edges S G hG _ _ _
    rw [← hWe]
    split_ifs with h
    · exact (List.count_eq_one_of_mem hnd h).symm
    · exact (List.count_eq_zero_of_not_mem h).symm
  have hcnt : ∀ u s : Γ, s ∈ S →
      ((Finset.univ.filter fun t : Fin (Fintype.card J) =>
          s(u, u * s) ∈ (W (eqv.symm t)).2.edges).card : ℚ) = D * C := by
    intro u s hs
    have hs1 : s ≠ 1 := fun h => one_not_mem_of S G hG (h ▸ hs)
    rw [Finset.card_filter,
      Equiv.sum_comp eqv.symm (fun j => if s(u, u * s) ∈ (W j).2.edges then 1 else 0)]
    simp only [hWend]
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type, sum_count_edgesL u s hs1, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    push_cast
    simp only [fun i => hdsC i s hs, hm]
    have h1 := congrFun hsum s
    have h2 := congrFun hsum s⁻¹
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [show (∑ i, (D : ℚ) * w i * (z i s + z i s⁻¹)) =
        D * (∑ i, w i * z i s) + D * (∑ i, w i * z i s⁻¹) by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring), h1, h2, ← mul_add, hxs s hs]
  obtain ⟨k, hk⟩ : ∃ k, k = (Finset.univ.filter fun t : Fin (Fintype.card J) =>
      s((1 : Γ), 1 * s0) ∈ (W (eqv.symm t)).2.edges).card := ⟨_, rfl⟩
  have hkq : (k : ℚ) = D * C := by rw [hk]; exact hcnt 1 s0 hs0
  have hkpos : 0 < k := by
    have hD' : (0 : ℚ) < D := by exact_mod_cast hDpos
    have : (0 : ℚ) < k := by rw [hkq]; exact mul_pos hD' hC
    exact_mod_cast this
  have hkr : k ≤ Fintype.card J := by
    rw [hk]
    exact (Finset.card_filter_le _ _).trans (by simp)
  refine ⟨Fintype.card J, k, lt_of_lt_of_le hkpos hkr, hkpos,
    fun t => (eqv.symm t).2.2, fun t => (W (eqv.symm t)).1, fun t => (W (eqv.symm t)).2,
    fun t => hWham _, ?_⟩
  intro e he
  revert he
  refine Sym2.ind (fun a b => ?_) e
  intro he
  rw [SimpleGraph.mem_edgeSet, hG] at he
  have hb : s(a, b) = s(a, a * (a⁻¹ * b)) := by congr 1; group
  rw [hb]
  exact_mod_cast (hcnt a (a⁻¹ * b) he).trans hkq.symm

include hG in
/-- In a connected Cayley graph, a set containing `1` and closed under right multiplication by `S`
is everything. -/
lemma all_of_connected (hc : G.Connected) (X : Γ → Prop) (h1 : X 1)
    (hX : ∀ x s, X x → s ∈ S → X (x * s)) : ∀ g, X g := by
  intro g
  obtain ⟨p⟩ := hc.preconnected 1 g
  suffices h : ∀ u v (p : G.Walk u v), X u → X v from h 1 g p h1
  intro u v p
  induction p with
  | nil => exact id
  | @cons u v w h p ih =>
    intro hu
    apply ih
    have hs := (hG u v).1 h
    have := hX u _ hu hs
    rwa [mul_inv_cancel_left] at this

end Graph

end Theoreming.CayleyCover
