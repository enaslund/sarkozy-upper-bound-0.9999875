module

public import Supplement.PhysicalUpperMergeForms
public import Supplement.PhysicalUpperSoftNineTensor
public import Supplement.PhysicalUpperStrictField

/-! Field comparison for the physical DD, DS and SD records of Section 26.
The prime corrections are tensorized before application to arbitrary block labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Matrix Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.FiveType.Blocks Sarkozy.IndexSupport Sarkozy.Structured
open Sarkozy.SpectralC Sarkozy.Labellings Sarkozy.UpperComparison Sarkozy.Extraction Sarkozy.F7Repair
variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i,Fact (pr i).Prime] {k : Fin 3}
variable (hne : UpperNonempty pr) (φ : Pat (st k)) (hc : upperFate (ordinary (st k) φ)=.changed)
variable (hp : ∀ i,2^47 ≤ pr i) (h3 : ∀ i,pr i%4=3) (w : Target.Weil) (h4 : ∀ i,FourCycleBound (pr i))
local notation "hn₁" => UpperNonempty.one hne (PType.field (Prod.fst (st k))) (PType.field (Prod.snd (st k)))
local notation "hn₂" => UpperNonempty.two hne (PType.field (Prod.fst (st k))) (PType.field (Prod.snd (st k)))
local notation "P" => fun i => chosen (hp i) (h3 i) w (h4 i) (hn₁ i) (hn₂ i) φ hc
local notation "C" => fun i => originalPair (hn₂ i)

noncomputable def correctedField : LayerLaw pr hne (st k) φ :=
  LayerLaw.ofPrimeMixtures (hne:=hne) (J:=Unit) (fun _ _ => 1) (fun _ _ => zero_le_one)
    (fun _ => by simp) (fun i _ => (P i).component)

abbrev emit (z : ∀ i,HalfSpace (pr i) k × HalfSpace (pr i) k) (v : V k (Fin 2)) (i : ι) := merge (z i) v
abbrev blockTest (f : (Obj (st k) → BlockLabel pr) → ℝ) (x : ∀ i,HalfSpace (pr i) k) :=
  f (fun v i => x i (v.1,v.2,0))

theorem corrected_field_law :
    (correctedField pr hne φ hc hp h3 w h4).law=(blockLaw (fun i => (P i).pair)).map (emit pr) := by
  rw [←Strict.tensor_map_chart (fun i => (P i).pair) (fun _ => merge)]
  change FiniteLaw.tensor (fun i => layerMixture (J:=Unit) (fun _ => (1:ℝ)) _ _ (fun _ => (P i).component.law)) = _
  congr 1
  funext i
  apply law_ext
  intro y
  change (∑ _ : Unit,1*((P i).pair.map merge).weight y)=_
  rw [Fintype.sum_unique,one_mul]

theorem original_field_law :
    recOld pr hne (st k)=(blockLaw C).map (emit pr) := by
  rw [←Strict.tensor_map_chart C (fun _ => merge)]
  change FiniteLaw.tensor (fun i => graphLaw (G k (Fin 2)) (hn₂ i))=_
  congr 1
  funext i
  apply law_eq_of_expect
  intro f
  rw [FiniteLaw.expect_map,originalPair,pairLaw_expect]
  apply (graphLaw _ (hn₂ i)).expect_congr
  intro x
  apply congrArg f
  funext v
  rcases v with ⟨a,b,l⟩
  fin_cases l <;> rfl

private theorem field_form (Q : ∀ i,FiniteLaw (HalfSpace (pr i) k × HalfSpace (pr i) k))
    (f g : (Obj (st k) → BlockLabel pr) → ℝ) :
    ((blockLaw Q).map (emit pr)).expect (fun y => f (layerOf y 0)*g (layerOf y 1)) =
      blockTest pr f ⬝ᵥ ((piKron (fun i => Strict.matrixOf (Q i))) *ᵥ blockTest pr g) := by
  rw [FiniteLaw.expect_map,←Strict.block_pair_matrix]
  rfl

theorem field_test_norm (f : (Obj (st k) → BlockLabel pr) → ℝ) :
    mnrm (recHalf pr hne (st k)) (recU pr hne (st k)) f =
      √(NormBoundsPaper2.ip (fun i => (oldMarginal (hn₂ i)).weight) (blockTest pr f) (blockTest pr f)) := by
  have eq := half_density_eq _ _ (upper_layersSupported pr hne (st k).1.field (st k).2.field) f
  change (recOld pr hne (st k)).expect _=_ at eq
  erw [original_field_law pr hne,FiniteLaw.expect_map] at eq
  have left := Strict.block_left_ip C (fun i => (oldMarginal (hn₂ i)).weight)
    (fun i x => (original_marginals (hn₂ i) x).1) (blockTest pr f)
  rw [←left]
  exact (Real.sqrt_sq (Real.sqrt_nonneg _ : 0 ≤ mnrm (recHalf pr hne (st k)) (recU pr hne (st k)) f)).symm.trans (congrArg Real.sqrt eq.symm)

theorem field_change (f g : (Obj (st k) → BlockLabel pr) → ℝ) :
    recChangeForm pr hne (st k) (correctedField pr hne φ hc hp h3 w h4).law f g =
      blockTest pr f ⬝ᵥ ((piKron (fun i => Strict.matrixOf (P i).pair)) *ᵥ blockTest pr g)-
      blockTest pr f ⬝ᵥ ((piKron (fun i => Strict.matrixOf (C i))) *ᵥ blockTest pr g) := by
  let eval := fun (L : FiniteLaw (V k (Fin 2) → BlockLabel pr)) =>
    L.expect (fun y => f (layerOf y 0)*g (layerOf y 1))
  have hN := (pair_density_eq _ _ (correctedField pr hne φ hc hp h3 w h4).support f g).symm
  have hO := (pair_density_eq _ _ (upper_layersSupported pr hne (st k).1.field (st k).2.field) f g).symm
  unfold recChangeForm centredForm
  rw [sub_sub_sub_cancel_right]
  exact congrArg₂ (·-·)
    (hN.trans ((congrArg eval (corrected_field_law pr hne φ hc hp h3 w h4)).trans (field_form pr _ f g)))
    (hO.trans ((congrArg eval (original_field_law pr hne)).trans (field_form pr _ f g)))

theorem field_old_symm (f g : (Obj (st k) → BlockLabel pr) → ℝ) :
    blockTest pr f ⬝ᵥ ((piKron (fun i => Strict.matrixOf (C i))) *ᵥ blockTest pr g)=
    blockTest pr g ⬝ᵥ ((piKron (fun i => Strict.matrixOf (C i))) *ᵥ blockTest pr f) := by
  erw [←field_form,←field_form (pr:=pr) C g f,←original_field_law pr hne]
  have h := blockGraphLaw_expect_auto pr _ hn₂ (upLayerSwap _ _) (upLayerSwap_automorphism _ _)
    (fun y => f (layerOf y 0)*g (layerOf y 1))
  exact h.symm.trans (FiniteLaw.expect_congr _ (fun y => mul_comm _ _))

set_option maxHeartbeats 1200000 in
theorem pricedFullBounds (r : ℝ) (r0 : 0 ≤ r) (hr : ∀ i,rp (pr i) ≤ r) (small : r ≤ 1/1000) :
    FullBounds pr hne (st k) (correctedField pr hne φ hc hp h3 w h4).law r (perSym k.castSucc:ℝ) (perSkew k.castSucc:ℝ) := by
  constructor
  all_goals
    intro f g
    erw [field_change pr hne φ hc hp h3 w h4 f g,field_change pr hne φ hc hp h3 w h4 g f,
      field_test_norm pr hne f,field_test_norm pr hne g,field_old_symm pr hne g f]
  · have b := physical_block_comparison pr hn₁ hn₂ hp h3 w h4 φ hc r r0 hr small false (blockTest pr f) (blockTest pr g)
    dsimp only [Bool.false_eq_true,ite_false,NormBoundsPaper2.chg,printedPrice] at b
    convert b using 1
    · congr 1;norm_num;ring
    · rfl
  · have b := physical_block_comparison pr hn₁ hn₂ hp h3 w h4 φ hc r r0 hr small true (blockTest pr f) (blockTest pr g)
    dsimp only [ite_true,NormBoundsPaper2.chg,printedPrice] at b
    convert b using 1
    · congr 1;norm_num;ring
    · rfl

noncomputable def pricedFieldLayer (r : ℝ) (r0 : 0 ≤ r) (hr : ∀ i,rp (pr i) ≤ r) (small : r ≤ 1/1000) :
    Layer pr hne r (st k) φ (perSym k.castSucc:ℝ) (perSkew k.castSucc:ℝ) := by
  have h := pricedFullBounds pr hne φ hc hp h3 w h4 r r0 hr small
  exact Layer.ofFullBounds pr (correctedField pr hne φ hc hp h3 w h4) h.sym h.skew

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
