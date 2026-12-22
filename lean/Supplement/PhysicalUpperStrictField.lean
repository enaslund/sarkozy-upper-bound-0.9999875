module

public import Supplement.PhysicalUpperMergeForms
public import Supplement.PhysicalUpperStrictTensor
public import Supplement.PhysicalUpperStrictBlock

/-! The SS block estimates on the original field tests of the paper. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict
open Finset Matrix Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.IndexSupport
open Sarkozy.FiveType.Blocks Sarkozy.UpperComparison Sarkozy.Recentering Sarkozy.Structured
open scoped BigOperators
variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i,Fact (pr i).Prime]
    [∀ i,Nonempty (Half (ZMod (pr i)))] [∀ i,Nonempty (Full (ZMod (pr i)))]

noncomputable def fieldLaw (hne : UpperNonempty pr) (φ : Pattern)
    (hp : ∀ i,2^47≤pr i) (h3 : ∀ i,pr i%4=3) : LayerLaw pr hne (.S,.S) φ :=
  LayerLaw.ofPrimeMixtures (hne:=hne) (J:=Unit) (fun _ _ => 1) (fun _ _ => zero_le_one)
    (fun _ => by simp) (fun i _ => component φ (hp i) (h3 i))

abbrev physicalTest (f : (Position → BlockLabel pr) → ℝ) (x : ∀ i, Half (ZMod (pr i))) :=
  f (fun v i => x i v)

abbrev chartEmit (z : ∀ i, Half (ZMod (pr i)) × Half (ZMod (pr i))) (v : LayerVertex) (i : ι) :=
  emitHalves (z i) v

omit [∀ i,Nonempty (Full (ZMod (pr i)))] in
theorem new_field_law (hne : UpperNonempty pr) (φ : Pattern) (hp : ∀ i,2^47≤pr i) (h3 : ∀ i,pr i%4=3) :
    (fieldLaw pr hne φ hp h3).law = (blockLaw (fun i => repaired φ (hp i) (h3 i))).map (chartEmit pr) := by
  rw [←tensor_map_chart (fun i => repaired φ (hp i) (h3 i)) (fun _ => emitHalves)]
  change FiniteLaw.tensor (fun i => layerMixture (J:=Unit) (fun _ => (1:ℝ)) _ _ (fun _ => (component φ (hp i) (h3 i)).law)) = _
  congr 1
  funext i
  apply law_ext
  intro y
  change (∑ _ : Unit,1*((repaired φ (hp i) (h3 i)).map emitHalves).weight y) = _
  rw [Fintype.sum_unique,one_mul]

omit [∀ i,Nonempty (Half (ZMod (pr i)))] in
theorem old_field_law (hne : UpperNonempty pr) :
    recOld pr hne (.S,.S) = (blockLaw (fun i => oldPair (pr i))).map (chartEmit pr) := by
  rw [←tensor_map_chart (fun i => oldPair (pr i)) (fun _ => emitHalves)]
  change FiniteLaw.tensor (fun i => graphLaw (fieldGraph .E .E (Fin 2)) (hne.two _ _ i)) = _
  congr 1
  funext i
  apply law_eq_of_expect
  intro f
  rw [actual_old,FiniteLaw.expect_map,oldPair,FiniteLaw.expect_map]
  apply FiniteLaw.expect_congr
  intro x
  apply congrArg f
  funext v
  rcases v with ⟨a,b,k⟩
  fin_cases k <;> rfl

omit [∀ i,Nonempty (Half (ZMod (pr i)))] [∀ i,Nonempty (Full (ZMod (pr i)))] in
private theorem form_on_chart (P : ∀ i,FiniteLaw (Half (ZMod (pr i)) × Half (ZMod (pr i))))
    (f g : (Position → BlockLabel pr) → ℝ) :
    ((blockLaw P).map (chartEmit pr)).expect (fun y => f (layerOf y 0)*g (layerOf y 1)) =
      physicalTest pr f ⬝ᵥ ((piKron (fun i => matrixOf (P i))) *ᵥ physicalTest pr g) := by
  rw [FiniteLaw.expect_map,←block_pair_matrix]
  rfl

theorem field_norm (hne : UpperNonempty pr) (f : (Position → BlockLabel pr) → ℝ) :
    mnrm (recHalf pr hne (.S,.S)) (recU pr hne (.S,.S)) f =
      √(NormBoundsPaper2.ip (blockHalfWeight pr) (physicalTest pr f) (physicalTest pr f)) := by
  have eq := half_density_eq _ _ (upper_layersSupported pr hne .E .E) f
  change (recOld pr hne (.S,.S)).expect _ = _ at eq
  erw [old_field_law pr hne,FiniteLaw.expect_map] at eq
  have left := block_left_ip (fun i => oldPair (pr i)) (blockHalfWeight pr) (fun _ a => (old_coupling a).1) (physicalTest pr f)
  rw [←left]
  exact (Real.sqrt_sq (show 0 ≤ Structured.mnrm (recHalf pr hne (.S,.S)) (recU pr hne (.S,.S)) f from Real.sqrt_nonneg _)).symm.trans (congrArg Real.sqrt eq.symm)

theorem field_change (hne : UpperNonempty pr) (φ : Pattern) (hp : ∀ i,2^47≤pr i) (h3 : ∀ i,pr i%4=3)
    (f g : (Position → BlockLabel pr) → ℝ) :
    recChangeForm pr hne (.S,.S) (fieldLaw pr hne φ hp h3).law f g =
      physicalTest pr f ⬝ᵥ ((piKron (newMatrices pr φ hp h3)) *ᵥ physicalTest pr g) -
      physicalTest pr f ⬝ᵥ ((piKron (oldMatrices pr)) *ᵥ physicalTest pr g) := by
  let eval := fun (L : FiniteLaw (LayerVertex → BlockLabel pr)) =>
    L.expect (fun y => f (layerOf y 0)*g (layerOf y 1))
  have hN := (pair_density_eq _ _ (fieldLaw pr hne φ hp h3).support f g).symm
  have hO := (pair_density_eq _ _ (upper_layersSupported pr hne .E .E) f g).symm
  unfold recChangeForm centredForm
  rw [sub_sub_sub_cancel_right]
  exact congrArg₂ (·-·)
    (hN.trans ((congrArg eval (new_field_law pr hne φ hp h3)).trans (form_on_chart pr _ f g)))
    (hO.trans ((congrArg eval (old_field_law pr hne)).trans (form_on_chart pr _ f g)))

omit [∀ i,Nonempty (Half (ZMod (pr i)))] in
theorem old_block_symm (hne : UpperNonempty pr) (f g : (Position → BlockLabel pr) → ℝ) :
    physicalTest pr f ⬝ᵥ ((piKron (oldMatrices pr)) *ᵥ physicalTest pr g) =
      physicalTest pr g ⬝ᵥ ((piKron (oldMatrices pr)) *ᵥ physicalTest pr f) := by
  unfold oldMatrices
  erw [←form_on_chart,←form_on_chart (pr:=pr) (fun i => oldPair (pr i)) g f,←old_field_law pr hne]
  have h := blockGraphLaw_expect_auto pr _ (hne.two .E .E) (upLayerSwap _ _) (upLayerSwap_automorphism .E .E)
    (fun y => f (layerOf y 0)*g (layerOf y 1))
  exact h.symm.trans (FiniteLaw.expect_congr _ (fun y => mul_comm _ _))

set_option maxHeartbeats 1500000 in
/-- The actual changed SS record on a physical block, at the printed price
for each sign. All of its tests are allowed, including non-factorized ones. -/
theorem fieldFullBounds (hne : UpperNonempty pr) (φ : Pattern) (hp : ∀ i,2^47≤pr i) (h3 : ∀ i,pr i%4=3)
    (r : ℝ) (hr : ∀ i,(√(pr i:ℝ))⁻¹ ≤ r) (hr₀ : 0≤r) (hsmall : r≤1/100) :
    FullBounds pr hne (.S,.S) (fieldLaw pr hne φ hp h3).law r 1.208 1.208 := by
  constructor
  all_goals
    intro f g
    erw [field_change pr hne φ hp h3 f g,field_change pr hne φ hp h3 g f,field_norm pr hne f,field_norm pr hne g,old_block_symm pr hne g f]
  · have h := block_comparison pr φ hp h3 r hr hr₀ hsmall true (physicalTest pr f) (physicalTest pr g)
    dsimp only [ite_true,NormBoundsPaper2.chg] at h
    convert h using 1
    · congr 1
      norm_num
      ring
    · ring
  · have h := block_comparison pr φ hp h3 r hr hr₀ hsmall false (physicalTest pr f) (physicalTest pr g)
    dsimp only [NormBoundsPaper2.chg] at h
    convert h using 1
    · congr 1
      norm_num
      ring
    · ring

noncomputable def fieldLayer (hne : UpperNonempty pr) (φ : Pattern) (hp : ∀ i,2^47≤pr i) (h3 : ∀ i,pr i%4=3)
    (r : ℝ) (hr : ∀ i,(√(pr i:ℝ))⁻¹ ≤ r) (hr₀ : 0≤r) (hsmall : r≤1/100) :
    Layer pr hne r (.S,.S) φ 1.208 1.208 := by
  have h := fieldFullBounds pr hne φ hp h3 r hr hr₀ hsmall
  exact Layer.ofFullBounds pr (fieldLaw pr hne φ hp h3) h.sym h.skew

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict
