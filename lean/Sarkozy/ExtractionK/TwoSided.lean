module

public import Sarkozy.ExtractionK.SoftCollisionGeneral
public import Sarkozy.ExtractionK.SoftGeneralCorollaries

@[expose] public section

/-!
# Two-sided cross supports (Corollary 16.17(d))

The two copies of the half graph have the same law. Their cross incidences may
differ. Swapping the copies changes the orientation matrix to its negative
transpose `skT ς` and transposes the soft coefficients.
-/

open scoped BigOperators
open Finset

namespace Sarkozy.ExtractionK

open Sarkozy.Labellings Sarkozy.Extraction

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Natural row bound for an arbitrary cross mask. The two strata are summed
before applying the operator bound. -/
theorem sk_coll_rowSum_natural (hW : WeilBound F) (G : OrientedGraph U) (ς : U → U → ℤ)
    (hς : ∀ j k, ς j k ≠ 0 → (ς j k : F) ≠ 0) (hne : (injLabellings F G).Nonempty)
    {n : ℕ} (hn : Fintype.card U ≤ n)
    (hS1 : ∀ i, coarseError (rowsDeg0 G i) (Fintype.card F) n < 1)
    (D : U × U → ℝ) (hD : ∀ e, |D e| ≤ 1) {ν : ℤ} (hν : quadraticChar F (ν : F) = -1)
    (x : U → F) (hx : Function.Injective x) :
    ∑ y ∈ injLabellings F G, skCollKerColl ς D x y / (injLabellings F G).card ≤
      collisionDnat G ς (Fintype.card F) n := by
  let ord : U → ℕ := fun i => ((Fintype.equivFin U) i).val
  have hi : Function.Injective ord := Fin.val_injective.comp (Fintype.equivFin U).injective
  let q : ℝ := Fintype.card F
  have hq : 0 < q := by unfold q; exact_mod_cast (Fintype.card_pos (α := F))
  have h1 := sk_coll_rowSum_le_gN hW G ς hς hne hn hS1 (fun _ _ => ord)
    (fun _ _ _ _ _ _ => @hi _ _) D hD hν x hx
  have h2 := sk_coll_rowSum2_le_gN hW G ς hς hne hn hS1 (fun _ => ord)
    (fun _ => hi) D hD hν x hx
  simp only [sk_collKerColl_eq, add_div, sum_add_distrib]
  refine (add_le_add h1 h2).trans ?_
  have ha := collisionD1_le G ς (fun _ _ => ord) hq hS1
  have hb := collisionD2_le G ς (fun _ => ord) hq hS1
  have hfactor : collisionUps G ς q n * (q * collisionLint G q n)⁻¹ * ∑ i, ∑ j, collisionA G ς i j =
      collisionUps G ς q n / collisionLint G q n * (q⁻¹ * ∑ i, ∑ j, collisionA G ς i j) := by
    simp only [mul_inv, div_eq_mul_inv]
    ring
  rw [hfactor] at ha
  exact (add_le_add ha hb).trans_eq (by unfold collisionDnat; rw [mul_add])

/-- The natural Schur bound `√(D_Z D_X)` for the full soft collision operator
of an arbitrary signed cross mask and all soft coefficients of modulus at most one. -/
theorem sk_soft_collision_two_sided (hW : WeilBound F) (G : OrientedGraph U) (ς : U → U → ℤ)
    (hς : ∀ j k, ς j k ≠ 0 → (ς j k : F) ≠ 0) (hne : (injLabellings F G).Nonempty)
    {n : ℕ} (hn : Fintype.card U ≤ n)
    (hS1 : ∀ i, coarseError (rowsDeg0 G i) (Fintype.card F) n < 1)
    (D : U × U → ℝ) (hD : ∀ e, |D e| ≤ 1) {ν : ℤ} (hν : quadraticChar F (ν : F) = -1) :
    Sarkozy.Influence.OpBound (injLabellings F G) (injLabellings F G)
      (fun x y => skCollKerColl ς D x y / (injLabellings F G).card)
      (Real.sqrt (collisionDnat G ς (Fintype.card F) n *
        collisionDnat G (skT ς) (Fintype.card F) n)) := by
  have hinj : ∀ x ∈ injLabellings F G, Function.Injective x := fun x hx a b hab => by
    simp only [injLabellings, mem_filter, mem_univ, true_and] at hx
    exact hx.1 a (mem_univ _) b (mem_univ _) hab
  have hpos : ∀ x y : U → F, 0 ≤ skCollKerColl ς D x y / (injLabellings F G).card := by
    intro x y
    rw [sk_collKerColl_eq]
    exact div_nonneg (add_nonneg (sk_collKer1_nonneg ς D hD x y) (sk_collKer2_nonneg ς D hD x y)) (by positivity)
  have hrow := fun x hx => sk_coll_rowSum_natural hW G ς hς hne hn hS1 D hD hν x (hinj x hx)
  have hcol : ∀ y ∈ injLabellings F G, ∑ x ∈ injLabellings F G,
      skCollKerColl ς D x y / (injLabellings F G).card ≤ collisionDnat G (skT ς) (Fintype.card F) n := by
    intro y hy
    have h := sk_coll_rowSum_natural hW G (skT ς) (skT_castF ς hς) hne hn hS1
      (fun e => D e.swap) (fun e => hD e.swap) hν y (hinj y hy)
    convert h using 1
    refine sum_congr rfl fun x _ => ?_
    rw [sk_collKerColl_eq, sk_collKerColl_eq, sk_collKer1_swap ς D x y, sk_collKer2_swap ς D x y]
  obtain ⟨x, hx⟩ := hne
  exact Sarkozy.Influence.opBound_schur hpos
    ((sum_nonneg fun y _ => hpos x y).trans (hrow x hx))
    ((sum_nonneg fun y _ => hpos y x).trans (hcol x hx)) hrow hcol

/-- A uniform bound for the special-label sum in the leaf factor. -/
private theorem leafS_le_uniform (G : OrientedGraph U) (ς : U → U → ℤ)
    {n : ℕ} (hn : Fintype.card U ≤ n) (w : U → U → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (B : ℝ) (hB : 0 ≤ B) (hcap : ∀ i j, w i j ≤ B) (s : ℕ) :
    leafS G ς w s ≤ n * B := by
  unfold leafS
  split_ifs with hne
  · apply sup'_le
    intro i _
    have hsig : 0 ≤ leafSigma ς w i (leafH0 G i s) := by
      unfold leafSigma
      split_ifs
      · exact le_inf' _ _ fun H _ => sum_nonneg fun j _ => hw i j
      · exact le_rfl
    calc ∑ j, w i j - leafSigma ς w i (leafH0 G i s) / 2 ≤ ∑ j, w i j := by linarith
      _ ≤ ∑ _ : U, B := sum_le_sum fun j _ => hcap i j
      _ = Fintype.card U * B := by simp
      _ ≤ n * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hB
  · positivity

/-- The two uniform factors of the dense leaf, for integrated and cover vertices. -/
noncomputable def denseLeafFactor (q b : ℝ) (n' n d s : ℕ) : ℝ :=
  (1 + coarseError s q n' + (Real.sqrt q)⁻¹ ^ 2 * 2 ^ s * (n * (2 : ℝ) ^ d)) / (1 - b)

theorem dense_leaf_factors (G : OrientedGraph U) (ς : U → U → ℤ)
    {n d : ℕ} (hn : Fintype.card U ≤ n) (hd : ∀ i, rowsDeg0 G i ≤ d)
    (q : ℝ) {b : ℝ} (hb : b < 1) (s : ℕ) :
    leafFm G ς q n b s ≤ denseLeafFactor q b n n d s ∧
    leafFrho G ς q n b s ≤ denseLeafFactor q b (2 * n) n (2 * d) s := by
  have hCU (i j : U) : rowsCU G ς i j ≤ d :=
    (card_le_card (filter_subset _ _)).trans (hd i)
  have hMg (i j : U) : rowsMg G ς i j ≤ d :=
    (card_le_card (filter_subset _ _)).trans (hd j)
  have hm := leafS_le_uniform G ς hn (weightM G ς) (weightM_nonneg G ς) ((2 : ℝ)^d)
    (by positivity) (fun i j => pow_le_pow_right₀ (by norm_num) (hCU i j)) s
  have hc := leafS_le_uniform G ς hn (weightRho G ς) (weightRho_nonneg G ς) ((2 : ℝ)^(2 * d))
    (by positivity) (fun i j => pow_le_pow_right₀ (by norm_num)
      (show rowsMg G ς j i + rowsCU G ς j i ≤ 2 * d by have := hMg j i; have := hCU j i; omega)) s
  constructor
  · unfold leafFm denseLeafFactor
    gcongr
  · unfold leafFrho denseLeafFactor
    push_cast
    gcongr

/-- The product of the four families of factors used by a dense certificate record.
`Fr` is the undecided subset of its actual cross mask. -/
noncomputable def denseLeafProd (G : OrientedGraph U) (q b : ℝ) (n d : ℕ)
    (Fr : Finset (U × U)) (V W Cx Cz : Finset U) (ordX ordZ : U → ℕ) : ℝ :=
  (∏ u ∈ univ \ (V ∪ Cx), denseLeafFactor q b n n d (intS G ordX Fr u)) *
  (∏ i ∈ Cz, denseLeafFactor q b (2 * n) n (2 * d)
    (coverRowS G Cz ordZ (Fr.filter (fun e => e.2 ∈ Cz)) i)) *
  (∏ u ∈ univ \ (W ∪ Cz), denseLeafFactor q b n n d (intS G ordZ (Fr.image Prod.swap) u)) *
   ∏ i ∈ Cx, denseLeafFactor q b (2 * n) n (2 * d)
    (coverRowS G Cx ordX ((Fr.image Prod.swap).filter (fun e => e.2 ∈ Cx)) i)

theorem leafProd_le_denseLeafProd (G : OrientedGraph U) (ς : U → U → ℤ) {n d : ℕ}
    (hn : Fintype.card U ≤ n) (hd : ∀ i, rowsDeg0 G i ≤ d) (q : ℝ) {b : ℝ} (hb : b < 1)
    (Fr : Finset (U × U)) (V W Cx Cz : Finset U) (ordX ordZ : U → ℕ) :
    leafProd G ς q n b Fr V W Cx Cz ordX ordZ ≤ denseLeafProd G q b n d Fr V W Cx Cz ordX ordZ := by
  unfold leafProd leafProdOf denseLeafProd
  have hm (s : ℕ) := (dense_leaf_factors G ς hn hd q hb s).1
  have hc (s : ℕ) := (dense_leaf_factors G ς hn hd q hb s).2
  have m0 (s : ℕ) := leafFm_nonneg G ς (q := q) (n := n) hb s
  have c0 (s : ℕ) := leafFrho_nonneg G ς (q := q) (n := n) hb s
  gcongr <;> first
    | apply hm
    | apply hc
    | exact fun _ _ => m0 _
    | exact fun _ _ => c0 _
    | exact prod_nonneg fun _ _ => m0 _
    | exact prod_nonneg fun _ _ => c0 _
    | exact prod_nonneg fun _ _ => (m0 _).trans (hm _)
    | exact prod_nonneg fun _ _ => (c0 _).trans (hc _)
    | apply mul_nonneg
  all_goals repeat' first
    | apply mul_nonneg
    | exact prod_nonneg fun _ _ => (m0 _).trans (hm _)
    | exact prod_nonneg fun _ _ => (c0 _).trans (hc _)

variable {p : ℕ} [Fact p.Prime]

/-- The nonstar bound for a single certified leaf on any loop-free physical mask
`Ex`, using the `χ(y_j-x_i)` convention. The auxiliary complete orientation only
represents signs; the partition, witnesses, free pairs and all four orders refer
to `Ex`. Covers in the transposed calculation use the transposed free pairs. -/
theorem sk_dense_nonstar_leaf (hW : WeilBound (ZMod p)) (hp2 : p ≠ 2)
    (h4 : FourCycleBound p)
    (G : OrientedGraph U) {d : ℕ} (hd : ∀ i, rowsDeg0 G i ≤ d)
    (hne : (injLabellings (ZMod p) G).Nonempty) {n : ℕ} (hn : Fintype.card U ≤ n) {ehat : ℝ}
    (hehat : ∀ i, coarseError (rowsDeg0 G i) p n ≤ ehat) (hehat1 : ehat < 1)
    (Ex P A : Finset (U × U)) (hEx : ∀ e ∈ Ex, e.1 ≠ e.2) (hcls : IsClassDatum Ex (P, A))
    {k : ℕ} (w : Fin k → U × U) (hw : IsWitness Ex P A w)
    (hcard : ∀ i, (twoCycleComponent (witnessIdx P w) i).card ≤ 2)
    (Cx Cz : Finset U) (hcov : IsCover Ex P A w Cx Cz) (ordX ordZ : U → ℕ)
    (hordX : Function.Injective ordX) (hordZ : Function.Injective ordZ)
    (hX0 : ∀ a ∈ Cx, ∀ b, b ∉ Cx → ordX a < ordX b)
    (hZ0 : ∀ a ∈ Cz, ∀ b, b ∉ Cz → ordZ a < ordZ b)
    (hX1 : ∀ a, a ∉ univ \ (witV w ∪ Cx) → ∀ b ∈ univ \ (witV w ∪ Cx), ordX a < ordX b)
    (hZ1 : ∀ a, a ∉ univ \ (witW w ∪ Cz) → ∀ b ∈ univ \ (witW w ∪ Cz), ordZ a < ordZ b)
    (Dsk : U × U → ℝ) (hDsk : ∀ e, |Dsk e| ≤ 1)
    (f h : (U → ZMod p) → ℝ) :
    |(graphLaw G hne).expect (fun x => f x * (graphLaw G hne).expect (fun x' =>
        (∑ S ∈ cls Ex P A, ∏ e ∈ S, (Dsk e * (quadraticChar (ZMod p) (x' e.2 - x e.1) : ℝ))) * h x'))| ≤
      (Real.sqrt p)⁻¹ ^ k *
        Real.sqrt (2 ^ (recordExp G (Ex \ (P ∪ A)) (witV w) (witW w) ordX ordZ +
            2 * twoCycleCount (witnessIdx P w)) *
          denseLeafProd G p ehat n d (Ex \ (P ∪ A)) (witV w) (witW w) Cx Cz ordX ordZ) *
        rowsR G p n univ ^ 2 / (1 - ehat) ^ k *
        Real.sqrt ((graphLaw G hne).expect (fun x => f x ^ 2)) *
        Real.sqrt ((graphLaw G hne).expect (fun x => h x ^ 2)) := by
  let label := Fintype.equivFin U
  let σ (i j : U) : ℤ := if label i < label j then 1 else if label j < label i then -1 else 0
  have hσ (i j : U) : σ i j = 0 ∨ σ i j = 1 ∨ σ i j = -1 := by
    simp only [σ]; split_ifs <;> simp
  have hanti (i j : U) : σ j i = -σ i j := by
    rcases lt_trichotomy (label i) (label j) with hlt | heq | hgt
    · simp [σ, hlt, not_lt_of_gt hlt]
    · simp [σ, heq]
    · simp [σ, hgt, not_lt_of_gt hgt]
  have hσE (e : U × U) (he : e ∈ Ex) : σ e.1 e.2 ≠ 0 := by
    have hne' := fun h => hEx e he (label.injective h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · simp [σ, hlt]
    · simp [σ, hgt, not_lt_of_gt hgt]
  let b (e : U × U) : ℝ := Dsk e * (quadraticChar (ZMod p) (σ e.1 e.2 : ZMod p) : ℝ)
  have hb (e : U × U) : |b e| ≤ 1 := by
    unfold b
    rw [abs_mul]
    by_cases h0 : (σ e.1 e.2 : ZMod p) = 0
    · simp [h0]
    · have hχ : |(quadraticChar (ZMod p) (σ e.1 e.2 : ZMod p) : ℝ)| = 1 := by
        exact_mod_cast quadraticChar_abs_eq_one h0
      rw [hχ, mul_one]
      exact hDsk e
  have hterm (e : U × U) (he : e ∈ Ex) (x y : U → ZMod p) :
      b e * chiPair σ e x y = Dsk e * (quadraticChar (ZMod p) (y e.2 - x e.1) : ℝ) := by
    have h0 : (σ e.1 e.2 : ZMod p) ≠ 0 := by
      rcases (hσ e.1 e.2).resolve_left (hσE e he) with h | h <;> simp [h]
    unfold b chiPair
    rw [map_mul, Int.cast_mul]
    rcases quadraticChar_dichotomy h0 with h | h <;> simp [h]
  have hleaf := sk_soft_extraction_leaf_twoCycles_g hW hp2 h4 G σ hσ hanti hne hn hehat hehat1
    Ex P A hσE hcls w hw hcard Cx Cz hcov ordX ordZ hordX hordZ hX0 hZ0 hX1 hZ1 b hb f h
  have hker (x y : U → ZMod p) :
      ∑ S ∈ cls Ex P A, ∏ e ∈ S, (b e * chiPair σ e x y) =
        ∑ S ∈ cls Ex P A, ∏ e ∈ S, (Dsk e * (quadraticChar (ZMod p) (y e.2 - x e.1) : ℝ)) := by
    refine sum_congr rfl fun S hS => prod_congr rfl fun e he => ?_
    exact hterm e (mem_sdiff.mp ((mem_cls.mp hS).2 he)).1 x y
  simp only [hker] at hleaf
  refine hleaf.trans ?_
  have hprod := leafProd_le_denseLeafProd G σ hn hd (p : ℝ) hehat1
    (Ex \ (P ∪ A)) (witV w) (witW w) Cx Cz ordX ordZ
  gcongr

end Sarkozy.ExtractionK
