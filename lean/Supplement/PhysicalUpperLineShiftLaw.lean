module

public import Supplement.PhysicalUpperLineShiftKernel
public import Supplement.PhysicalUpperLineLayer

/-! An explicit accepting law for every upper emission pattern, preserving
both complete old half marginals before projection. Only the signed prices
are needed to use this construction for a comparison record. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.TranslationRepair
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperComparison
open Sarkozy.Recentering Sarkozy.F7Repair Sarkozy.Structured

variable {t : PType × PType} (φ : pattern t)
section Prime
variable {p : ℕ} [Fact p.Prime]
abbrev Site (t : PType × PType) := t.1.field.Obj × t.2.field.Obj × Fin 2
abbrev source (j : Chamber) : Site t := upEmission (t.1.pat φ.1) (t.2.pat φ.2) (querySource j)
abbrev target (j : Chamber) : Site t := upEmission (t.1.pat φ.1) (t.2.pat φ.2) (queryTarget j)
def read (z : Labels (Site t) p × Labels (Site t) p) (v : Site t) : ZMod p :=
  if v.2.2=0 then z.1 v else z.2 v

variable (hn : (injLabellings (ZMod p) (fieldGraph t.1.field t.2.field (Fin 2))).Nonempty)
noncomputable abbrev base := graphLaw (fieldGraph t.1.field t.2.field (Fin 2)) hn
local notation "M" => base hn
variable (hp : 2^47≤p) (w : WeilBound (ZMod p))
noncomputable abbrev graphPair := pair (source φ) (target φ) M (graphLaw_weight_translate _ hn) hp w

noncomputable def prime : PrimeLayerLaw p t φ where
  law := (graphPair φ hn hp w).map read
  feasible y hy k := by
    obtain ⟨z,hz,rfl⟩ := (map_weight_ne_zero _ _ _).mp hy
    change (M).weight z.1*((M).weight z.2*_)≠0 at hz
    have hl := (graphLaw_weight_ne_zero _ hn _).mp (left_ne_zero_of_mul hz)
    have hr := (graphLaw_weight_ne_zero _ hn _).mp (left_ne_zero_of_mul (right_ne_zero_of_mul hz))
    fin_cases k
    · exact layer_feasible _ _ 0 z.1 hl
    · exact layer_feasible _ _ 1 z.2 hr
  queries y hy j := by
    classical
    obtain ⟨z,hz,rfl⟩ := (map_weight_ne_zero _ _ _).mp hy
    change (M).weight z.1*((M).weight z.2*kernel (roots (source φ) (target φ) z.1 z.2))≠0 at hz
    have H := right_ne_zero_of_mul (right_ne_zero_of_mul hz)
    unfold kernel at H
    split at H
    next h =>
      have hh := (mem_filter.mp h).2 j
      change quadraticChar (ZMod p) (0-(z.1 (source φ j)-z.2 (target φ j)))=1 at hh
      change quadraticChar (ZMod p) (z.2 (target φ j)-z.1 (source φ j))=1
      rwa [show 0-(z.1 (source φ j)-z.2 (target φ j))=z.2 (target φ j)-z.1 (source φ j) by abel] at hh
    next => exact (H rfl).elim
  translate c y := by
    let e := shift (V:=Site t) c
    apply map_weight_equivariant (graphPair φ hn hp w) read (e.prodCongr e) e _ _ y
    · intro z
      have eq (x : Labels (Site t) p) : (M).weight (e x)=(M).weight x := graphLaw_weight_translate _ hn c x
      have ed : roots (source φ) (target φ) (e z.1) (e z.2)=roots (source φ) (target φ) z.1 z.2 := by
        funext j;exact add_sub_add_right_eq_sub _ _ _
      change (M).weight (e z.1)*((M).weight (e z.2)*kernel (roots (source φ) (target φ) (e z.1) (e z.2)))=_
      rw [eq,eq,ed];rfl
    · intro z
      funext v
      change read _ v=read z v+c
      dsimp only [read]
      split <;> rfl

theorem prime_marginals (k : Fin 2) :
    ((prime φ hn hp w).law.map (fun y=>layerOf y k))=(M).map (fun y=>layerOf y k) := by
  apply law_eq_of_expect
  intro f
  change (((graphPair φ hn hp w).map read).map _).expect f=_
  simp only [FiniteLaw.expect_map]
  have left : margX (graphPair φ hn hp w)=M := law_ext (sum_row (source φ) (target φ) M (graphLaw_weight_translate _ hn) hp w)
  have right : margY (graphPair φ hn hp w)=M := law_ext (sum_col (source φ) (target φ) M (graphLaw_weight_translate _ hn) hp w)
  fin_cases k
  · exact (expect_fst _ (fun y => f (layerOf y 0))).trans (congrArg (fun μ => FiniteLaw.expect μ (fun y=>f (layerOf y 0))) left)
  · exact (expect_snd _ (fun y => f (layerOf y 1))).trans (congrArg (fun μ => FiniteLaw.expect μ (fun y=>f (layerOf y 1))) right)

end Prime

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι→ℕ) [∀ i,Fact (pr i).Prime]
variable (hnB : UpperNonempty pr) (hB : ∀ i,2^47≤pr i) (W : Target.Weil)
noncomputable def layer : LayerLaw pr hnB t φ :=
  LayerLaw.ofPrimeMixtures (hne:=hnB) (J:=Unit) (fun _ _=>1) (fun _ _=>zero_le_one)
    (fun _=>by simp) (fun i _=>prime φ (hnB.two _ _ i) (hB i) (weilBound_of_target W _ (by have := hB i;omega)))

theorem layer_law : (layer φ pr hnB hB W).law=FiniteLaw.tensor
    (fun i=>(prime φ (hnB.two _ _ i) (hB i) (weilBound_of_target W _ (by have := hB i;omega))).law) := by
  let P i := (prime φ (hnB.two _ _ i) (hB i) (weilBound_of_target W _ (by have := hB i;omega))).law
  change FiniteLaw.tensor (fun i=>layerMixture (J:=Unit) (fun _=>(1:ℝ)) _ _ (fun _=>P i))=_
  congr 1
  funext i
  apply law_ext
  intro x
  change (∑ _ : Unit,1*(P i).weight x)=(P i).weight x
  rw [Fintype.sum_unique,one_mul]

theorem full_marginals (k : Fin 2) (f : (t.1.field.Obj × t.2.field.Obj → BlockLabel pr) → ℝ) :
    (layer φ pr hnB hB W).law.expect (fun y=>f (layerOf y k))=(recOld pr hnB t).expect (fun y=>f (layerOf y k)) := by
  rw [layer_law]
  let P i := (prime φ (hnB.two _ _ i) (hB i) (weilBound_of_target W _ (by have := hB i;omega))).law
  let O i := graphLaw (fieldGraph t.1.field t.2.field (Fin 2)) (hnB.two _ _ i)
  let L := fun i (y : Site t → ZMod (pr i)) => layerOf y k
  let F := fun u : ∀ i,t.1.field.Obj × t.2.field.Obj → ZMod (pr i) => f (fun v i=>u i v)
  have h := congrArg (fun M' => (FiniteLaw.pi M').expect F) (funext (fun i=>prime_marginals φ (hnB.two _ _ i) (hB i)
    (weilBound_of_target W _ (by have := hB i;omega)) k))
  change (FiniteLaw.tensor P).expect _=(FiniteLaw.tensor O).expect _
  let T := fun y : Site t → BlockLabel pr => f (layerOf y k)
  have ep : (FiniteLaw.tensor P).expect T=(FiniteLaw.pi P).expect (fun x=>F (fun i=>L i (x i))) := expect_tensor_eq_sum P T
  have eo : (FiniteLaw.tensor O).expect T=(FiniteLaw.pi O).expect (fun x=>F (fun i=>L i (x i))) := expect_tensor_eq_sum O T
  exact ep.trans ((DensityMoments.expect_pi_map P L F).symm.trans (h.trans ((DensityMoments.expect_pi_map O L F).trans eo.symm)))

end Sarkozy.RecordInduction.UpperRepair.TranslationRepair
