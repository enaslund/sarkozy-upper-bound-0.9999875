module

public import Supplement.PhysicalBlocks
public import Sarkozy.BlockInputs.PositiveRoot
public import Sarkozy.PartV.CoherentDictionarySymmetry

/-! The selected middle roots are products of positive prime weights. Their
chamber and layer cuts use the untilted half laws, including on the last
piece with the 39-support coherent weight. -/

@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRoot

open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.FiveType Sarkozy.Cuts Sarkozy.BlockAdapter
  Sarkozy.BlockInputs Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.Selected

abbrev Vertex := ZMod 6 × Fin 2

noncomputable def weight (p : ℕ) [Fact p.Prime] : Root → (Vertex → ZMod p) → ℝ
  | .uniform => fun _ => 1
  | .individual u => individualWeight p u
  | .coherent => coherentWeight p CoherentDictionary.dictionary39 (67/40) (1/100)

theorem weight_pos (p : ℕ) [Fact p.Prime] (s : Root) (x : Vertex → ZMod p) :
    0 < weight p s x := by
  cases s with
  | uniform => exact zero_lt_one
  | individual u => exact individualWeight_pos p u x
  | coherent => exact coherentWeight_pos p _ _ (by norm_num : (0 : ℚ) < 1/100) x

theorem chamber_flip (p : ℕ) [Fact p.Prime] (s : Root) (x : Vertex → ZMod p) :
    weight p s (x ∘ (recordData (Fin 2)).cut.flip) = weight p s x := by
  cases s with
  | uniform => rfl
  | individual u => exact individualWeight_recordFlip p u x
  | coherent =>
    have he : x ∘ (recordData (Fin 2)).cut.flip = x ∘ g6Vert 5 :=
      funext fun v => congrArg x (recordFlip_eq v)
    simp only [weight, coherentWeight, he,
      coherentScore_g6 p _ CoherentDictionary.dictionary39_invariant]

theorem layer_flip (p : ℕ) [Fact p.Prime] (s : Root) (x : Vertex → ZMod p) :
    weight p s (x ∘ recordLayer.cut.flip) = weight p s x := by
  cases s with
  | uniform => rfl
  | individual u => exact individualWeight_layerFlip p u x
  | coherent =>
    have he : x ∘ recordLayer.cut.flip = x ∘ layerSwapMap (ZMod 6) :=
      funext fun v => congrArg x (layerFlip_eq v)
    simp only [weight, coherentWeight, he, coherentScore39_layerSwap]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i, Fact (pr i).Prime]
  (hne : MiddleNonempty pr)

/-- The selected root on the block is exactly the tensor of the normalized
reweighted prime laws. -/
theorem law_eq_tensor (s : Root) : s.law pr hne =
    FiniteLaw.tensor fun i => reweight (graphLaw (recordGraph (Fin 2)) (hne.L2 i))
      (weight (pr i) s) (fun x => (weight_pos (pr i) s x).le)
      (expect_pos_of_pos _ (weight_pos (pr i) s)) := by
  let primeLaw (i : ι) : Root → FiniteLaw (Vertex → ZMod (pr i)) := fun
    | .uniform => graphLaw (recordGraph (Fin 2)) (hne.L2 i)
    | .individual u => individualRoot (pr i) u (hne.L2 i)
    | .coherent => coherentRoot (pr i) CoherentDictionary.dictionary39 (67/40)
        (by norm_num : (0 : ℚ) < 1/100) (hne.L2 i)
  have tensor : s.law pr hne = FiniteLaw.tensor fun i => primeLaw i s := by cases s <;> rfl
  rw [tensor]
  apply congrArg (fun laws : ∀ i, FiniteLaw (Vertex → ZMod (pr i)) => FiniteLaw.tensor laws)
  funext i
  cases s with
  | uniform =>
    apply Peyre.law_ext
    intro x
    change _ = 1 * _ / (graphLaw _ _).expect (fun _ => 1)
    rw [FiniteLaw.expect_const, one_mul, div_one]
  | individual u => exact individualRoot_eq_reweight (pr i) u _
  | coherent =>
    apply Peyre.law_ext
    intro x
    change _ * _ / _ = _ * _ / _
    rw [mul_comm]
    rfl

/-- The prime quadratic-form bounds in the fixed half-law chart. -/
def PrimeCap (D : SpecData Vertex) (s : Root) (g B : ℝ) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (hn : (injLabellings (ZMod p) D.G).Nonempty) (f : (D.cut.Half → ZMod p) → ℝ),
    -(g * (√(p : ℝ))⁻¹) * Recentering.nrm (D.halfLaw hn) f ^ 2 ≤
      kernelForm (D.halfLaw hn) (D.halfLaw hn) (wKer D hn (weight p s)) f f ∧
    kernelForm (D.halfLaw hn) (D.halfLaw hn) (wKer D hn (weight p s)) f f ≤
      (1 + B / p) * Recentering.nrm (D.halfLaw hn) f ^ 2

private theorem norm_sq_eq {α : Type*} [Fintype α] (μ : FiniteLaw α) (f : α → ℝ) :
    Recentering.nrm μ f ^ 2 = μ.expect (fun x => f x * f x) := by
  exact Real.sq_sqrt (μ.expect_nonneg fun x => mul_self_nonneg _)

theorem chamber_form (s : Root)
    (φ ψ : ((chamberCut 0).Half → Fin 2 → BlockLabel pr) → ℝ) :
    (chamberCut 0).form (lawL (objLaw (s.law pr hne))) φ ψ =
      kernelForm (halfPi (Fin 2) pr hne.L2) (halfPi (Fin 2) pr hne.L2)
        (fun x y => ∏ i, wKer (recordData (Fin 2)) (hne.L2 i) (weight (pr i) s) (x i) (y i))
        (φ ∘ blockRows (Fin 2) pr) (ψ ∘ blockRows (Fin 2) pr) := by
  unfold wKer
  rw [← SpecData.block_cut_form_w (recordData (Fin 2)) hne.L2 (fun i => weight (pr i) s)
    (fun i y => (weight_pos (pr i) s y).le) (fun i => expect_pos_of_pos _ (weight_pos (pr i) s))]
  change (objLaw (s.law pr hne)).expect _ = _
  rw [expect_objLaw, law_eq_tensor, expect_tensor_eq_sum]
  rfl

theorem chamber_block (s : Root) {g B X L b : ℝ} (hg : 0 ≤ g) (hB : 0 ≤ B)
    (hX : 1 < X) (hXb : X ≤ b) (hbp : ∀ i, b ≤ pr i) (hLs : ∑ i, Real.log (pr i) ≤ L)
    (hgp : ∀ i, g * (√(pr i : ℝ))⁻¹ < 1)
    (hp : ∀ i, PrimeCap (recordData (Fin 2)) s g B (pr i)) :
    RootEnvelope (s.datum pr hne) (g * Real.exp (B * L / (X * Real.log X))) (√b)⁻¹ := by
  set D := s.datum pr hne
  have hL : D.compL = lawL (objLaw (s.law pr hne)) := by cases s <;> rfl
  have hF : D.compF 0 =
      lawL (patternLaw (fold 0) (objLaw (blockGraphLaw pr (foldGraph (Fin 2)) hne.F2))) := by
    cases s <;> rfl
  constructor
  · intro φ ψ
    change (chamberCut 0).form D.compL φ ψ - _ * (chamberCut 0).form (D.compF 0) φ ψ =
      (chamberCut 0).form D.compL ψ φ - _ * (chamberCut 0).form (D.compF 0) ψ φ
    rw [form_symm_of_flip_inv (chamberCut 0) (flip_inv_of_inv6 D.compL_inv6) φ ψ,
      D.compF0_positive.symmetric φ ψ]
  · intro φ
    change 0 ≤ (chamberCut 0).form D.compL φ φ - _ * (chamberCut 0).form (D.compF 0) φ φ
    rw [hL, hF, chamber_form, blockFoldForm (Fin 2) pr hne.L2 hne.F2 φ]
    have h := wKer_block_lower (recordData (Fin 2)) pr hne.L2 (fun i => weight (pr i) s)
      (fun i => chamber_flip (pr i) s) hg hB hX hXb hbp hLs hgp
      (fun i f => (hp i (hne.L2 i) f).1) (fun i f => (hp i (hne.L2 i) f).2)
      (φ ∘ blockRows (Fin 2) pr)
    rw [norm_sq_eq] at h
    exact sub_nonneg.mpr h

def LayerBound (s : Root) (d r : ℝ) : Prop :=
  let F := middleBlockFieldLaws pr hne (s.law pr hne)
  reservedCut.Below (-(d * r) • signedIntegral (midComponent F (false, ⟨.L, ()⟩)).weight)
    (signedIntegral (midComponent F (true, ⟨.L, ()⟩)).weight)

theorem layer_block (s : Root) {g B X L b : ℝ} (hg : 0 ≤ g) (hB : 0 ≤ B)
    (hX : 1 < X) (hXb : X ≤ b) (hbp : ∀ i, b ≤ pr i) (hLs : ∑ i, Real.log (pr i) ≤ L)
    (hgp : ∀ i, g * (√(pr i : ℝ))⁻¹ < 1)
    (hp : ∀ i, PrimeCap recordLayer s g B (pr i)) :
    LayerBound pr hne s (g * Real.exp (B * L / (X * Real.log X))) (√b)⁻¹ := by
  set D := recordLayer
  set μ := FiniteLaw.pi fun i => D.halfLaw (hne.L2 i)
  set K := fun x y : (∀ i, D.cut.Half → ZMod (pr i)) =>
    ∏ i, wKer D (hne.L2 i) (weight (pr i) s) (x i) (y i)
  set φ : ZMod 6 → ZMod 6 := id
  have htwo (F G : (reservedCut.Half → BlockLabel pr) → ℝ) :
      reservedCut.form (signedIntegral (emit (s.law pr hne) (midEmission φ)).weight) F G =
        kernelForm μ μ K ((F ∘ slotRows (ZMod 6) φ) ∘ blockHalfRows pr D)
          ((G ∘ slotRows (ZMod 6) φ) ∘ blockHalfRows pr D) := by
    rw [reservedForm_two, law_eq_tensor]
    exact tensor_cut_expect_w D pr hne.L2 (fun i => weight (pr i) s)
      (fun i y => (weight_pos (pr i) s y).le) (fun i => expect_pos_of_pos _ (weight_pos (pr i) s))
      (F ∘ slotRows (ZMod 6) φ) (G ∘ slotRows (ZMod 6) φ)
  have hdiag (F : (reservedCut.Half → BlockLabel pr) → ℝ) :
      reservedCut.form (signedIntegral (emit (blockGraphLaw pr (recordGraph (Fin 1)) hne.L1)
        (midDiagEmission φ)).weight) F F = μ.expect (fun ξ =>
        ((F ∘ slotRows (ZMod 6) φ) ∘ blockHalfRows pr D) ξ *
        ((F ∘ slotRows (ZMod 6) φ) ∘ blockHalfRows pr D) ξ) := by
    rw [reservedForm_diag, pi_expect_equiv (fun i => D.halfLaw (hne.L2 i))
      (fun i => graphLaw (recordGraph (Fin 1)) (hne.L1 i))
      (fun i => precomp (layerHalfEquiv (ZMod 6) (recordGraph (Fin 2)) recordGraph_swap) _)
      (fun i y => layerHalfLaw_weight (ZMod 6) (recordGraph (Fin 2)) recordGraph_swap
        (recordGraph (Fin 1)) recordGraph_restricts (hne.L2 i) (hne.L1 i) y)]
    unfold blockGraphLaw
    rw [expect_tensor_eq_sum]
    rfl
  have hdiagPos := emit_positive (blockGraphLaw pr (recordGraph (Fin 1)) hne.L1)
    (midDiagEmission φ) reservedCut (midDiagEmission_reserved φ)
  have hK (x y) : K y x = K x y :=
    prod_congr rfl fun i _ => wKer_symm D (hne.L2 i) (layer_flip (pr i) s) (y i) (x i)
  let Λ := signedIntegral (emit (s.law pr hne) (midEmission φ)).weight
  let Δ := signedIntegral (emit (blockGraphLaw pr (recordGraph (Fin 1)) hne.L1)
    (midDiagEmission φ)).weight
  constructor
  · intro F G
    change reservedCut.form Λ F G - _ * reservedCut.form Δ F G =
      reservedCut.form Λ G F - _ * reservedCut.form Δ G F
    dsimp only [Λ, Δ]
    rw [htwo, htwo, kernelForm_symm μ K hK, hdiagPos.symmetric F G]
  · intro F
    change 0 ≤ reservedCut.form Λ F F - _ * reservedCut.form Δ F F
    dsimp only [Λ, Δ]
    rw [htwo, hdiag]
    have h := wKer_block_lower D pr hne.L2 (fun i => weight (pr i) s)
      (fun i => layer_flip (pr i) s) hg hB hX hXb hbp hLs hgp
      (fun i f => (hp i (hne.L2 i) f).1) (fun i f => (hp i (hne.L2 i) f).2)
      ((F ∘ slotRows (ZMod 6) φ) ∘ blockHalfRows pr D)
    rw [norm_sq_eq] at h
    exact sub_nonneg.mpr h

end Sarkozy.RecordInduction.MiddleRoot
