module

public import Supplement.PhysicalUpperLineMatchingField

/-! Both published CL brackets and preservation of full field marginals. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.ConstantLine
open Finset Matrix Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperComparison Sarkozy.FiveType.Blocks
open Sarkozy.IndexSupport Sarkozy.Extraction Sarkozy.SpectralC Sarkozy.F7Repair Sarkozy.Recentering
variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i,Fact (pr i).Prime]
variable (hn : UpperNonempty pr) (φ : pattern state) (h3 : ∀ i,pr i%4=3)
local notation "hN" => UpperNonempty.two hn FType.E FType.L

private theorem signed_add {x y n m o o' K : ℝ} (hx : x=n-o) (hy : y=m-o') (ho : o'=o)
    (h : |(1/2)*n+(1/2)*m-1*o|≤K) : |(x+y)/2|≤K := by
  rw [hx,hy,ho]; convert h using 1;congr 1;ring

private theorem signed_sub {x y n m o o' K : ℝ} (hx : x=n-o) (hy : y=m-o') (ho : o'=o)
    (h : |(1/2)*n+(-(1/2))*m-0*o|≤K) : |(x-y)/2|≤K := by
  rw [hx,hy,ho]; convert h using 1;congr 1;ring

noncomputable def priced (hp : ∀ i,2^47≤pr i) (w : Target.Weil) (four : ∀ i,FourCycleBound (pr i))
    (r : ℝ) (r0 : 0≤r) (hr : ∀ i,rp (pr i)≤r) (small : r≤1/1000) :
    Layer pr hn r state φ (price false:ℝ) (price true:ℝ) where
  toLayerLaw := layer pr hn φ h3 hp w
  sym f g := by
    have h := tensor_price pr hN (hn.two .L .E) hp h3 w four r r0 hr small false (test pr f) (test pr g)
    rw [old_norm pr hn φ f,old_norm pr hn φ g]
    exact signed_add (observed_change pr hn φ h3 hp w f g) (observed_change pr hn φ h3 hp w g f) (old_block_symm pr hn φ g f) h
  skew f g := by
    have h := tensor_price pr hN (hn.two .L .E) hp h3 w four r r0 hr small true (test pr f) (test pr g)
    rw [old_norm pr hn φ f,old_norm pr hn φ g]
    exact signed_sub (observed_change pr hn φ h3 hp w f g) (observed_change pr hn φ h3 hp w g f) (old_block_symm pr hn φ g f) h

theorem full_marginals (hp : ∀ i,2^47≤pr i) (w : Target.Weil) (k : Fin 2) (f : (FType.E.Obj × FType.L.Obj → BlockLabel pr) → ℝ) :
    (layer pr hn φ h3 hp w).law.expect (fun y => f (layerOf y k))=
      (recOld pr hn state).expect (fun y => f (layerOf y k)) := by
  rw [layer_law]
  let P := fun i => (prime (hN i) φ (hp i) (h3 i) (fieldWeil w (hp i))).law
  let O := fun i => graphLaw G (hN i)
  let L := fun i (y : X (pr i)) => layerOf y k
  let F := fun u : ∀ i,FType.E.Obj × FType.L.Obj → ZMod (pr i) => f (fun v i => u i v)
  have h := congrArg (fun M => (FiniteLaw.pi M).expect F) (funext (fun i => prime_marginals (hN i) φ (hp i) (h3 i) (fieldWeil w (hp i)) k))
  change (FiniteLaw.tensor P).expect _=(FiniteLaw.tensor O).expect _
  let T := fun y : V → BlockLabel pr => f (layerOf y k)
  have ep : (FiniteLaw.tensor P).expect T=(FiniteLaw.pi P).expect (fun x => F (fun i => L i (x i))) := expect_tensor_eq_sum P T
  have eo : (FiniteLaw.tensor O).expect T=(FiniteLaw.pi O).expect (fun x => F (fun i => L i (x i))) := expect_tensor_eq_sum O T
  exact ep.trans ((DensityMoments.expect_pi_map P L F).symm.trans (h.trans ((DensityMoments.expect_pi_map O L F).trans eo.symm)))

end Sarkozy.RecordInduction.UpperRepair.ConstantLine
