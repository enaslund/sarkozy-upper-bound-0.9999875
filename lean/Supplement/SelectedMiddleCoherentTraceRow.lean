module

public import Supplement.SelectedMiddleCoherentPrediction
public import Sarkozy.PositiveRoots.CoherentCovarianceNumerics

/-! Factorization of each of the 39 linear traces on the independent
rectangle. The support calculation identifies one or two informative
coordinates in a free core pair of every trace. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.PositiveRoots Sarkozy.SpectralC.TwoLabel Sarkozy.Labellings
open Sarkozy.Recentering Sarkozy.SpectralD CoreFibre PairTransform
open Sarkozy.PartV.CoherentDictionary Sarkozy.PositiveRoots.CoherentFrame
open Protected.PrivatePin (fullLaw)
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

def freeSide (S : Finset (Fin 4)) : Bool := decide (strength (fourMode false S)<strength (fourMode true S))
def coreMode (S : Support) := fourMode (freeSide (coreSupport false S)) (coreSupport false S)
def privMode (S : Support) := twoMode (privateSupport false S)

def pureCore (S : Support) : Bool := decide (privateSupport false S=∅)

theorem classes : ∀ sc ∈ dictionary39,
    (coreSupport true sc.1).Nonempty ∧ (coreSupport false sc.1).Nonempty ∧
    (if pureCore sc.1 then
      privateSupport true sc.1=∅ ∧ privateSupport false sc.1=∅ ∧ strength (coreMode sc.1)=2
    else 0<strength (coreMode sc.1) ∧ 0<strength (privMode sc.1) ∧
      (strength (coreMode sc.1)=2 ∨ strength (privMode sc.1)=2)) := by decide +kernel

theorem cost_total :
    (dictionary39.map (fun sc => |sc.2| *(if pureCore sc.1 then (8:ℚ) else 1))).sum=130/15 := by decide +kernel

noncomputable def traceK (S : Support) (x y : Full p) := Ksoft x y*(Real.sqrt p*chamberTrace S x y)

noncomputable def traceRow (S : Support) (x : Full p) :=
  recOp (fullLaw p) (traceK S) (fun _ => 1) x

noncomputable def integrand (S : Support) (x : Full p) (z : ZMod p) :=
  StarMatrix.psi (coreSupport true S) z x.1.val *
    factors (twoMode (privateSupport true S)) x.2.val z *
    coreMoment (coreSupport false S) x.2 z * privateMoment (privMode S) x.1 z

theorem trace_row (S : Support) (x : Full p) :
    traceRow S x=Real.sqrt p*(fieldLaw p).expect (integrand S x) := by
  let kL (z : ZMod p) := StarMatrix.psi (coreSupport true S) z x.1.val*factors (twoMode (privateSupport true S)) x.2.val z
  let kC (D : CoreT (ZMod p)) (z : ZMod p) := Rk D x.2*StarMatrix.psi (coreSupport false S) z D.val
  let kP (s : PairT (ZMod p)) (z : ZMod p) := Rk x.1 s*factors (privMode S) s.val z
  have point (y : Full p) : traceK S x y*1=
      Real.sqrt p*(fieldLaw p).expect (fun z => kL z*kC y.1 z*kP y.2 z) := by
    rw [traceK,chamberTrace_core,mul_one,ip,←FiniteLaw.expect_const_mul,←FiniteLaw.expect_const_mul,←FiniteLaw.expect_const_mul]
    apply (fieldLaw p).expect_congr; intro z
    simp only [two_factors,Ksoft,kL,kC,kP,privMode]; ring
  unfold traceRow recOp
  simp only [point,FiniteLaw.expect_const_mul]
  rw [Cuts.expect_comm]
  congr 1
  apply (fieldLaw p).expect_congr; intro z
  rw [fullLaw,FiniteLaw.expect_product]
  simp only [FiniteLaw.expect_const_mul,FiniteLaw.expect_mul_const]
  rfl

theorem core_off_trace (hp : 2^45 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (S : Support)
    (hS : 0<strength (coreMode S)) (b : PairT (ZMod p)) (z : ZMod p) (hz : ¬hits b.val z) :
    |coreMoment (coreSupport false S) b z| ≤ corePrice (coreMode S) p := by
  let side := freeSide (coreSupport false S)
  have H := core_off hp h3 w (!side) (coreSupport false S)
  simp only [Bool.not_not] at H
  exact H hS b z hz

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem hits_finset (b : PairT (ZMod p)) (z : ZMod p) : z ∈ ({b.val.1,b.val.2} : Finset (ZMod p)) ↔ hits b.val z := by
  simp [hits,eq_comm]

theorem pure_feature_norm (hp : 2^45 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (S : Support)
    (hS : strength (coreMode S)=2) (b : PairT (ZMod p)) :
    nrm (fieldLaw p) (coreMoment (coreSupport false S) b) ≤ 144/100*rad p := by
  let A : Finset (ZMod p) := {b.val.1,b.val.2}
  have card : A.card ≤ 2 := card_le_two
  have off (z : ZMod p) (hz : z∉A) : |coreMoment (coreSupport false S) b z| ≤ 20000*rad p^2 := by
    have H := core_off_trace hp h3 w S (by omega) b z (fun h => hz ((hits_finset b z).mpr h))
    simpa only [corePrice,hS,ite_true] using H
  have E := exceptional_bound A 2 card (coreMoment (coreSupport false S) b)
    (fun z _ => core_abs hp h3 w _ _ z) off
  rw [rad_sq] at E
  have r0 : 0<rad p := rad_pos
  have rs := rad_small hp
  have s2 := pow_le_pow_left₀ r0.le rs 2
  have e4 := mul_le_mul_of_nonneg_left s2 (sq_nonneg (rad p))
  apply (abs_le_of_sq_le_sq' (E.trans _) (by positivity)).2
  push_cast; nlinarith only [e4,sq_nonneg (rad p)]

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem star_cost (hp : 2^45 ≤ p) (S : Finset (Fin 4)) : coreStarPrice p S ≤ 5*rad p := by
  have F : coreStarFactor S ≤ 4 := by unfold coreStarFactor; split <;> norm_num
  have d := core_density_small_40 (by omega : 2^40 ≤ p)
  have sd : Real.sqrt (coreCubeDensity p/16) ≤ 5/4 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith only [d]⟩
  have sr : Real.sqrt ((p:ℝ)⁻¹)=rad p := by rw [rad_sq,Real.sqrt_sq (rad_pos (p:=p)).le]
  rw [coreStarPrice,sr]
  have hi := mul_le_mul F sd (Real.sqrt_nonneg _) (by norm_num)
  exact mul_le_mul_of_nonneg_right (hi.trans_eq (by norm_num)) (rad_pos (p:=p)).le

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
