module

public import Supplement.SelectedMiddleL20TiltCubicPairArms
public import Sarkozy.PositiveRoots.CoherentLeadingIdentity

/-! A signed test density on the full uniform six-label chart realizes independent
core and private tests, including across label collisions. Only the indicated
coordinates of the true physical feature frame enter this comparison. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
open Finset Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD Sarkozy.PositiveRoots
open Protected.PrivatePin (fullLaw)
open scoped ComplexConjugate
local notation "𝒮₆" => StarMatrix.supports (Fin 6)

section Signed
variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y]

/-- Density of the pushforward of `f μ` relative to the uniform law on the target. -/
noncomputable def density (μ : FiniteLaw X) (label : X→Y) (f : X→ℝ) (y : Y) :=
  (Fintype.card Y:ℝ)*μ.expect (fun x=>if label x=y then f x else 0)

theorem density_test (μ : FiniteLaw X) (label : X→Y) (f : X→ℝ) (g : Y→ℝ) :
    (FiniteLaw.uniform Y).expect (fun y=>density μ label f y*g y)=μ.expect (fun x=>f x*g (label x)) := by
  have ne : (Fintype.card Y:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [density,FiniteLaw.expect_uniform,mul_assoc,←FiniteLaw.expect_mul_const,←mul_sum]
  rw [mul_div_cancel_left₀ _ ne,←Sarkozy.JointRows.StarOps.expect_finset_sum]
  apply μ.expect_congr; intro x
  simp [ite_mul]

theorem density_form (μ : FiniteLaw X) (label : X→Y) (f : X→ℝ) (K : Y→Y→ℝ) :
    kernelForm (FiniteLaw.uniform Y) (FiniteLaw.uniform Y) K (density μ label f) (density μ label f)=
    kernelForm μ μ (fun x y=>K (label x) (label y)) f f := by
  simp only [kernelForm_apply]
  rw [density_test]
  apply μ.expect_congr; intro x
  congr 1
  have e := density_test μ label f (K (label x))
  simpa only [mul_comm] using e

end Signed

variable {p : ℕ} [Fact p.Prime]
variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def independentTest (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) (x : Full p) :=
  center coreLaw u x.1+v x.2

theorem independent_mean (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) (hv : pairLaw.expect v=0) :
    (fullLaw p).expect (independentTest u v)=0 := by
  simp only [fullLaw,independentTest,FiniteLaw.expect_product,FiniteLaw.expect_add,FiniteLaw.expect_const,
    hv,add_zero,expect_center]

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
private theorem graph_mean (i : Idx18) (t : ZMod p) (hn : (injLabellings (ZMod p) G6).Nonempty) :
    (graphLaw G6 hn).expect (physicalFeature i t)=0 := by
  let μ := graphLaw G6 hn
  let one : (Fin 6→ZMod p)→ℂ := fun _=>1
  let zero : (Fin 6→ZMod p)→ℂ := fun _=>0
  have h1 : StarMatrix.muE μ.weight one=1 := by
    change ∑ x, (μ.weight x:ℂ)*1=1
    simp only [mul_one,←Complex.ofReal_sum,μ.total,Complex.ofReal_one]
  have cent : StarMatrix.cent μ.weight one=zero := by funext x; simp [StarMatrix.cent,h1,one,zero]
  have hc := CoherentFrame.featAdj_cent μ.weight μ.total (graphWeight_inv G6 hn) one
  rw [cent] at hc
  have h := congrFun (congrFun hc (emb18 i)) t
  have az := actual_adj μ i t (fun _=>0)
  have ao := actual_adj μ i t (fun _=>1)
  change _=StarMatrix.featAdj μ.weight 𝒮₆ one (emb18 i) t at h
  change StarMatrix.featAdj μ.weight 𝒮₆ zero (emb18 i) t=_ at az
  change StarMatrix.featAdj μ.weight 𝒮₆ one (emb18 i) t=_ at ao
  rw [az,ao] at h
  simpa only [mul_zero,mul_one,FiniteLaw.expect_const,Complex.ofReal_zero,Complex.ofReal_eq_zero] using h.symm

omit [Nonempty (CoreT (ZMod p))] in
private theorem core_point (i : Group true) (t) (C : CoreT (ZMod p)) (b : PairT (ZMod p)) :
    physicalFeature i.val t (labels (C,b))=coreFeatureValue i t C := by
  apply feature_local
  intro k hk
  have h := support_sites i.val hk
  simp only [i.property,↓reduceIte] at h
  fin_cases k <;> first | rfl | simp [coreSites] at h

omit [Nonempty (PairT (ZMod p))] in
private theorem pair_point (i : Group false) (t) (C : CoreT (ZMod p)) (b : PairT (ZMod p)) :
    physicalFeature i.val t (labels (C,b))=pairFeatureValue i t b := by
  apply feature_local
  intro k hk
  have h := support_sites i.val hk
  simp only [i.property,Bool.false_eq_true,ite_false] at h
  fin_cases k <;> first | rfl | simp [pairSites] at h

private theorem core_mean (h6 : 6≤Fintype.card (ZMod p)) (hn : (injLabellings (ZMod p) G6).Nonempty)
    (i : Group true) (t : ZMod p) : coreLaw.expect (coreFeatureValue i t)=0 := by
  have h := graph_mean i.val t hn
  rw [graphLaw_eq_halfLaw h6 hn] at h
  rw [←halfLaw_core_marginal h6]
  refine Eq.trans ((halfLaw h6).expect_congr (fun x=>(core_point i t x.1 x.2).symm)) h

theorem chart_coordinate (h3 : p%4=3) (h6 : 6≤Fintype.card (ZMod p)) (hn : (injLabellings (ZMod p) G6).Nonempty)
    (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) (hv : pairLaw.expect v=0) (a : Both) (t : ZMod p) :
    let μ := FiniteLaw.uniform (Fin 6→ZMod p)
    let H := density (fullLaw p) labels (independentTest u v)
    StarMatrix.featAdj μ.weight 𝒮₆ (fun x=>(H x:ℂ)) (index a) t=joint hn u v a t := by
  let μ := FiniteLaw.uniform (Fin 6→ZMod p)
  let H := density (fullLaw p) labels (independentTest u v)
  have e (i : Idx18) : StarMatrix.featAdj μ.weight 𝒮₆ (fun x=>(H x:ℂ)) (emb18 i) t=
      ((fullLaw p).expect (fun x=>independentTest u v x*physicalFeature i t (labels x)):ℂ) := by
    rw [actual_adj]
    apply congrArg Complex.ofReal
    simp_rw [mul_comm (physicalFeature i t _) (H _)]
    exact density_test _ _ _ _
  cases a with
  | inl i =>
    change StarMatrix.featAdj μ.weight 𝒮₆ _ (emb18 i.val) t=coefficients hn u v true i t
    rw [e,core_coordinate h6]
    apply congrArg Complex.ofReal
    have mean := core_mean h6 hn i t
    simp only [fullLaw,FiniteLaw.expect_product,independentTest,core_point,center,add_mul,sub_mul,FiniteLaw.expect_add,
      FiniteLaw.expect_sub,FiniteLaw.expect_const,FiniteLaw.expect_mul_const,hv,zero_mul,add_zero,FiniteLaw.expect_const_mul,
      mean,mul_zero,sub_zero]
    exact coreLaw.expect_congr (fun x=>mul_comm _ _)
  | inr i =>
    change StarMatrix.featAdj μ.weight 𝒮₆ _ (emb18 i.val) t=coefficients hn u v false i t
    rw [e,pair_coordinate h3 h6]
    apply congrArg Complex.ofReal
    simp only [fullLaw,FiniteLaw.expect_product,independentTest,pair_point,add_mul,FiniteLaw.expect_add,FiniteLaw.expect_const_mul,
      FiniteLaw.expect_mul_const,expect_center,zero_mul,zero_add,FiniteLaw.expect_const]
    exact pairLaw.expect_congr (fun x=>mul_comm _ _)

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
