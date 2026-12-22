module

public import Supplement.PhysicalUpperLineDenseLayer

/-! Tensor the corrected dense LE or EL prime laws over each physical upper
block. The two full block marginals agree with the old two-layer graph law
on arbitrary joint tests of an entire half. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperComparison

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i, Fact (pr i).Prime]
  (hn : UpperNonempty pr) (v : Fin 3) (hp : ∀ i, P3 ≤ pr i) (h3 : ∀ i,pr i%4=3)
  (w : ∀ i, WeilBound (ZMod (pr i)))
  (D : ∀ i, ComponentEstimates v (hp i) (h3 i) (w i) (hn.one _ _ i) (hn.two _ _ i))
  (φ : pattern (LineSwap.state (isRL v))) (changed : upperFate (ordinary _ φ)=.changed)

noncomputable def denseBlockLayer : LayerLaw pr hn (LineSwap.state (isRL v)) φ :=
  LayerLaw.ofPrimeMixtures (hne:=hn) (J:=Unit) (fun _ _ => 1) (fun _ _ => zero_le_one)
    (fun _ => by simp) (fun i _ => densePrimeLayer v (hp i) (h3 i) (w i) _ _ (D i) φ changed)

theorem denseBlockLaw :
    (denseBlockLayer pr hn v hp h3 w D φ changed).law = FiniteLaw.tensor fun i =>
      (densePrimeLayer v (hp i) (h3 i) (w i) _ _ (D i) φ changed).law := by
  let P i := (densePrimeLayer v (hp i) (h3 i) (w i) _ _ (D i) φ changed).law
  change FiniteLaw.tensor (fun i => layerMixture (J:=Unit) (fun _ => (1:ℝ)) _ _ (fun _ => P i)) = _
  congr 1
  funext i
  apply law_ext
  intro x
  change (∑ _ : Unit,1*(P i).weight x)=(P i).weight x
  rw [Fintype.sum_unique,one_mul]

theorem denseBlock_marginals (k : Fin 2)
    (f : ((LineSwap.state (isRL v)).1.field.Obj × (LineSwap.state (isRL v)).2.field.Obj → BlockLabel pr) → ℝ) :
    (denseBlockLayer pr hn v hp h3 w D φ changed).law.expect (fun y => f (layerOf y k)) =
      (recOld pr hn (LineSwap.state (isRL v))).expect (fun y => f (layerOf y k)) := by
  rw [denseBlockLaw]
  let s := isRL v
  let P i := (densePrimeLayer v (hp i) (h3 i) (w i) _ _ (D i) φ changed).law
  let O i := graphLaw (fullGraph s) (hn.two _ _ i)
  let L := fun i (y : FullSites s → ZMod (pr i)) => layerOf y k
  let F := fun u : ∀ i,(LineSwap.state s).1.field.Obj × (LineSwap.state s).2.field.Obj → ZMod (pr i) =>
    f (fun a i => u i a)
  let T := fun y : FullSites s → BlockLabel pr => f (layerOf y k)
  have h := congrArg (fun μ => (FiniteLaw.pi μ).expect F)
    (funext (fun i => densePrimeLayer_marginals v (hp i) (h3 i) (w i) _ _ (D i) φ changed k))
  have ep : (FiniteLaw.tensor P).expect T = (FiniteLaw.pi P).expect (fun x => F (fun i => L i (x i))) :=
    expect_tensor_eq_sum P T
  have eo : (FiniteLaw.tensor O).expect T = (FiniteLaw.pi O).expect (fun x => F (fun i => L i (x i))) :=
    expect_tensor_eq_sum O T
  exact ep.trans ((DensityMoments.expect_pi_map P L F).symm.trans (h.trans ((DensityMoments.expect_pi_map O L F).trans eo.symm)))

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
