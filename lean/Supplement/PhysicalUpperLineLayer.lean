module

public import Supplement.PhysicalUpperLineField

/-! Both published LC brackets and preservation of full field marginals. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.LineConstant
open Finset Matrix Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperComparison Sarkozy.FiveType.Blocks
open Sarkozy.IndexSupport Sarkozy.Extraction Sarkozy.SpectralC Sarkozy.F7Repair Sarkozy.Recentering
variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i,Fact (pr i).Prime]
variable (hn : UpperNonempty pr) (φ : pattern state) (h3 : ∀ i,pr i%4=3)
local notation "hN" => UpperNonempty.two hn FType.L FType.E

private theorem signed_add {x y n m o o' K : ℝ} (hx : x=n-o) (hy : y=m-o') (ho : o'=o)
    (h : |(1/2)*n+(1/2)*m-1*o|≤K) : |(x+y)/2|≤K := by
  rw [hx,hy,ho]; convert h using 1;congr 1;ring

private theorem signed_sub {x y n m o o' K : ℝ} (hx : x=n-o) (hy : y=m-o') (ho : o'=o)
    (h : |(1/2)*n+(-(1/2))*m-0*o|≤K) : |(x-y)/2|≤K := by
  rw [hx,hy,ho]; convert h using 1;congr 1;ring

noncomputable def priced (hp : ∀ i,2^47≤pr i) (w : Target.Weil) (four : ∀ i,FourCycleBound (pr i))
    (r : ℝ) (r0 : 0≤r) (hr : ∀ i,rp (pr i)≤r) (small : r≤1/1000) :
    Layer pr hn r state φ (price false:ℝ) (price true:ℝ) where
  toLayerLaw := layer pr hn φ h3
  sym f g := by
    have h := tensor_price pr hN (hn.two .E .L) hp h3 w four r r0 hr small false (test pr f) (test pr g)
    rw [old_norm pr hn φ f,old_norm pr hn φ g]
    exact signed_add (observed_change pr hn φ h3 f g) (observed_change pr hn φ h3 g f) (old_block_symm pr hn φ g f) h
  skew f g := by
    have h := tensor_price pr hN (hn.two .E .L) hp h3 w four r r0 hr small true (test pr f) (test pr g)
    rw [old_norm pr hn φ f,old_norm pr hn φ g]
    exact signed_sub (observed_change pr hn φ h3 f g) (observed_change pr hn φ h3 g f) (old_block_symm pr hn φ g f) h

theorem prime_full_marginals {p : ℕ} [Fact p.Prime] (hN' : (injLabellings (ZMod p) G).Nonempty)
    (h3' : p%4=3) (k : Fin 2) :
    ((prime hN' φ h3').law.map (fun y => layerOf y k))=(graphLaw G hN').map (fun y => layerOf y k) := by
  apply law_eq_of_expect
  intro f
  change (((pairLaw hN' h3').map read).map _).expect f=_
  have first := FiniteLaw.expect_map ((pairLaw hN' h3').map read) (fun y => layerOf y k) f
  have second := FiniteLaw.expect_map (pairLaw hN' h3') read (f ∘ fun y => layerOf y k)
  have last := FiniteLaw.expect_map (graphLaw G hN') (fun y => layerOf y k) f
  apply (first.trans second).trans
  apply Eq.trans _ last.symm
  let mu := graphLaw G hN'
  have rows := LineEdge.marginals mu (· s) (· t) (uniform hN' s) (uniform hN' t) (by omega : p≠2)
  have left : margX (pairLaw hN' h3')=mu := law_ext fun x => (rows x).1
  have right : margY (pairLaw hN' h3')=mu := law_ext fun x => (rows x).2
  let F := fun y : X p => f (layerOf y 0)
  fin_cases k
  · exact (expect_fst (pairLaw hN' h3') F).trans (congrArg (fun M => FiniteLaw.expect M F) left)
  · apply (expect_snd (pairLaw hN' h3') F).trans ((congrArg (fun M => FiniteLaw.expect M F) right).trans ?_)
    apply Eq.symm
    exact graphLaw_expect_comp G hN' (upLayerSwap _ _) (upLayerSwap_automorphism .L .E) F

theorem full_marginals (k : Fin 2) (f : (FType.L.Obj × FType.E.Obj → BlockLabel pr) → ℝ) :
    (layer pr hn φ h3).law.expect (fun y => f (layerOf y k))=
      (recOld pr hn state).expect (fun y => f (layerOf y k)) := by
  rw [layer_law]
  let P := fun i => (prime (hN i) φ (h3 i)).law
  let O := fun i => graphLaw G (hN i)
  let L := fun i (y : X (pr i)) => layerOf y k
  let F := fun u : ∀ i,FType.L.Obj × FType.E.Obj → ZMod (pr i) => f (fun v i => u i v)
  have h := congrArg (fun M => (FiniteLaw.pi M).expect F) (funext (fun i => prime_full_marginals φ (hN i) (h3 i) k))
  change (FiniteLaw.tensor P).expect _=(FiniteLaw.tensor O).expect _
  let T := fun y : V → BlockLabel pr => f (layerOf y k)
  have ep : (FiniteLaw.tensor P).expect T=(FiniteLaw.pi P).expect (fun x => F (fun i => L i (x i))) := expect_tensor_eq_sum P T
  have eo : (FiniteLaw.tensor O).expect T=(FiniteLaw.pi O).expect (fun x => F (fun i => L i (x i))) := expect_tensor_eq_sum O T
  exact ep.trans ((DensityMoments.expect_pi_map P L F).symm.trans (h.trans ((DensityMoments.expect_pi_map O L F).trans eo.symm)))

end Sarkozy.RecordInduction.UpperRepair.LineConstant
