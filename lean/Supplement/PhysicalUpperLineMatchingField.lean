module

public import Supplement.PhysicalUpperLineMatchingLaw
public import Supplement.PhysicalUpperMergeMarginalsSelected
public import Sarkozy.DensityMoments.PrefixEqualityEvents

/-! Projection of the entire upper block to its six observed labels at
each prime, with all test coordinates retained jointly. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.ConstantLine
open Finset Matrix Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperComparison Sarkozy.FiveType.Blocks
open Sarkozy.IndexSupport Sarkozy.F7Repair Sarkozy.Structured
variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i,Fact (pr i).Prime]
variable (hn : UpperNonempty pr) (φ : pattern state) (h3 : ∀ i,pr i%4=3)
variable (hp : ∀i,2^47≤pr i) (w : Target.Weil)
local notation "hN" => UpperNonempty.two hn FType.E FType.L

noncomputable def layer : LayerLaw pr hn state φ :=
  LayerLaw.ofPrimeMixtures (hne:=hn) (J:=Unit) (fun _ _ => 1) (fun _ _ => zero_le_one)
    (fun _ => by simp) (fun i _ => prime (hN i) φ (hp i) (h3 i) (fieldWeil w (hp i)))

theorem layer_law : (layer pr hn φ h3 hp w).law=FiniteLaw.tensor (fun i => (prime (hN i) φ (hp i) (h3 i) (fieldWeil w (hp i))).law) := by
  change FiniteLaw.tensor (fun i => layerMixture (J:=Unit) (fun _ => (1:ℝ)) _ _ (fun _ => (prime (hN i) φ (hp i) (h3 i) (fieldWeil w (hp i))).law))=_
  congr 1
  funext i
  apply law_ext
  intro x
  change (∑ _ : Unit,1*((prime (hN i) φ (hp i) (h3 i) (fieldWeil w (hp i))).law.weight x))=_
  rw [Fintype.sum_unique,one_mul]

def test (f : halfTest pr) (x : ∀ i,Y (pr i)) := f (fun v i => x i v.1.2.1)

private theorem tensor_read (M : ∀ i,FiniteLaw (X (pr i)))
    (F : (∀ i,Y (pr i) × Y (pr i)) → ℝ) :
    (FiniteLaw.tensor M).expect (fun y => F (fun i => project (fun v => y v i)))=
      (blockLaw (fun i => (M i).map project)).expect F := by
  rw [expect_tensor_eq_sum]
  exact (DensityMoments.expect_pi_map M (fun _ => project) F).symm

theorem eval_form (M : ∀ i,FiniteLaw (X (pr i))) (f g : halfTest pr) :
    (FiniteLaw.tensor M).expect (fun y => pullTest pr φ f (layerOf y 0)*pullTest pr φ g (layerOf y 1))=
      test pr f ⬝ᵥ (piKron (fun i => Nine.Strict.matrixOf ((M i).map project)) *ᵥ test pr g) := by
  rw [←Nine.Strict.block_pair_matrix]
  exact tensor_read pr M (fun z => test pr f (fun i => (z i).1)*test pr g (fun i => (z i).2))

omit [Fintype ι] [DecidableEq ι] in
theorem new_project (i : ι) : ((prime (hN i) φ (hp i) (h3 i) (fieldWeil w (hp i))).law.map project)=repl (hN i) (hp i) (h3 i) (fieldWeil w (hp i)) := by
  exact prime_observes (hN i) φ (hp i) (h3 i) (fieldWeil w (hp i))

theorem old_norm (f : halfTest pr) : observedNorm pr hn φ f=
    √(NormBoundsPaper2.ip (fun i => (marginal (hN i)).weight) (test pr f) (test pr f)) := by
  have eq := half_density_eq _ _ (upper_layersSupported pr hn state.1.field state.2.field) (pullTest pr φ f)
  change (FiniteLaw.tensor (fun i => graphLaw G (hN i))).expect _=(observedNorm pr hn φ f)^2 at eq
  have left := Nine.Strict.block_left_ip (fun i => orig (hN i)) (fun i => (marginal (hN i)).weight)
    (fun i x => (Nine.Strict.weights_of_marginals _ _ (old_both (hN i) (hn.two .L .E i)) x).1) (test pr f)
  have readOld := tensor_read pr (fun i => graphLaw G (hN i)) (fun z => test pr f (fun i => (z i).1)*test pr f (fun i => (z i).1))
  exact (Real.sqrt_sq (Real.sqrt_nonneg _ : 0≤observedNorm pr hn φ f)).symm.trans
    (congrArg Real.sqrt ((eq.symm.trans readOld).trans left))

theorem observed_change (f g : halfTest pr) :
    observedForm pr hn φ (layer pr hn φ h3 hp w).law f g=
      test pr f ⬝ᵥ (piKron (fun i => Nine.Strict.matrixOf (repl (hN i) (hp i) (h3 i) (fieldWeil w (hp i)))) *ᵥ test pr g)-
      test pr f ⬝ᵥ (piKron (fun i => Nine.Strict.matrixOf (orig (hN i))) *ᵥ test pr g) := by
  let eval := fun (M : FiniteLaw (V → BlockLabel pr)) =>
    M.expect (fun y => pullTest pr φ f (layerOf y 0)*pullTest pr φ g (layerOf y 1))
  have hN' := (pair_density_eq _ _ (layer pr hn φ h3 hp w).support (pullTest pr φ f) (pullTest pr φ g)).symm
  have hO := (pair_density_eq _ _ (upper_layersSupported pr hn state.1.field state.2.field) (pullTest pr φ f) (pullTest pr φ g)).symm
  unfold observedForm recChangeForm centredForm
  rw [sub_sub_sub_cancel_right]
  let val := fun (L : ∀ i,FiniteLaw (Y (pr i) × Y (pr i))) => test pr f ⬝ᵥ (piKron (fun i => Nine.Strict.matrixOf (L i)) *ᵥ test pr g)
  have e := congrArg val (funext (new_project pr hn φ h3 hp w))
  have n := (eval_form pr φ (fun i => (prime (hN i) φ (hp i) (h3 i) (fieldWeil w (hp i))).law) f g).trans e
  exact congrArg₂ (·-·) (hN'.trans ((congrArg eval (layer_law pr hn φ h3 hp w)).trans n))
    (hO.trans (eval_form pr φ (fun i => graphLaw G (hN i)) f g))

include φ in
theorem old_block_symm (f g : halfTest pr) :
    test pr f ⬝ᵥ (piKron (fun i => Nine.Strict.matrixOf (orig (hN i))) *ᵥ test pr g)=
    test pr g ⬝ᵥ (piKron (fun i => Nine.Strict.matrixOf (orig (hN i))) *ᵥ test pr f) := by
  let M := fun i => graphLaw G (hN i)
  apply (eval_form pr φ M f g).symm.trans
  apply Eq.trans _ (eval_form pr φ M g f)
  have h := blockGraphLaw_expect_auto pr G hN (upLayerSwap _ _) (upLayerSwap_automorphism .E .L)
    (fun y => pullTest pr φ f (layerOf y 0)*pullTest pr φ g (layerOf y 1))
  exact h.symm.trans (FiniteLaw.expect_congr _ (fun y => mul_comm _ _))

end Sarkozy.RecordInduction.UpperRepair.ConstantLine
