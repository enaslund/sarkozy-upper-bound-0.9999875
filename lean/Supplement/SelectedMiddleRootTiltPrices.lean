module

public import Supplement.SelectedMiddleRootTiltReduction

/-! The six rational residual prices are outward enclosures for the two
unnormalized formulas of the selected layer resummation, uniformly for all
primes above each endpoint. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Resummed

open Sarkozy.PartV Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.PositiveRoots

namespace Prices
section Expressions
variable {α : Type*} [CommSemiring α]

def b (d : α) : α := 6+51*d
def lead (k d r : α) : α := k*(1+5*r)+b d*r
def selected (u r : α) : α := 2*u*(2+r)+u^2*(2+r)^2
def rawWeight (u r : α) : α := 1+selected u r
def mPhi (q d : α) : α := d*(1+q)^3
def nn (u r k d : α) : α := (lead k d r)^2+3969*16*selected u r
def sc (u q r d : α) : α := 128*mPhi q d+8*d^2*(1+q)^5+127*(20*u*r+16*u^2*q+2*u^2)
def cr (u q r d : α) : α := (256*mPhi q d+64*d^2*(1+q)^5)*rawWeight u r
def total (u q r k d : α) : α := nn u r k d+sc u q r d+cr u q r d
def inputCorrection (u q r : α) : α := 127*(9*rawWeight u r+2*(q+2*u*r+u^2))

/-- Coefficient of the raw quadratic-form remainder in units of the prime radius.
The argument `v` is the reciprocal of the half-conditioning lower bound. -/
def op (u q r k d v : α) : α := (2*lead k d r*(1+2*u*r+u^2)+total u q r k d*r)*v
/-- Coefficient of the centered raw row in units of inverse prime size. -/
def row (u q r k d v : α) : α := (total u q r k d+inputCorrection u q r+910*u^2+2*(1+u^2)*b d*v)*v
end Expressions

private def sqrt3 : ℚ := 575572605885605940203295811886263823/332306998946228968225951765070086144
private def sqrt7 : ℚ := 3516806712551699265918983838823053857/1329227995784915872903807060280344576
private def kBound : ℚ := (sqrt3+sqrt7)/2
private def rBound : Fin 6 → ℚ := ![1/32768,28683658739090503638390752372459/1329227995784915872903807060280344576,
  1/65536,1/131072,1/262144,1/1048576]

private theorem witnesses : (0 ≤ sqrt3 ∧ (3:ℚ) ≤ sqrt3^2) ∧ (0 ≤ sqrt7 ∧ (7:ℚ) ≤ sqrt7^2) ∧
    ∀ j : Fin 6, 0 ≤ rBound j ∧ Q j ≤ (rBound j)^2 ∧ Q j ≤ 1/2^30 := by decide +kernel

private theorem endpoints : ∀ j : Fin 6, let u := coefficient j; let q := Q j
    let r := rBound j; let d := 8/(1-q^2); let v := 1/(1-9*q);
    op u q r kBound d v  ≤  opPrice j ∧ row u q r kBound d v  ≤  rowPrice j := by decide +kernel

private theorem kappa_upper : Layer.kappa  ≤  (kBound:ℝ) := by
  obtain ⟨⟨h30,h3⟩,⟨h70,h7⟩,_⟩ := witnesses
  have h₃ : Real.sqrt 3  ≤  (sqrt3:ℝ) :=
    (Real.sqrt_le_iff).2 ⟨by exact_mod_cast h30,by exact_mod_cast h3⟩
  have h₇ : Real.sqrt 7  ≤  (sqrt7:ℝ) :=
    (Real.sqrt_le_iff).2 ⟨by exact_mod_cast h70,by exact_mod_cast h7⟩
  unfold Layer.kappa kBound; push_cast; linarith only [h₃,h₇]

private theorem monotone {u q r k d v Q R K D V : ℝ}
    (hu : 0 ≤ u) (hq : 0 ≤ q) (hr : 0 ≤ r) (hk : 0 ≤ k) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hqQ : q ≤ Q) (hrR : r ≤ R) (hkK : k ≤ K) (hdD : d ≤ D) (hvV : v ≤ V) :
    op u q r k d v ≤ op u Q R K D V ∧ row u q r k d v ≤ row u Q R K D V := by
  have hD := hd.trans hdD
  have hQ := hq.trans hqQ
  have hK := hk.trans hkK
  have hR := hr.trans hrR
  have hV := hv.trans hvV
  have hb : b d ≤ b D := by unfold b; gcongr
  have hb0 : 0 ≤ b d := by unfold b; positivity
  have hb1 := hb0.trans hb
  have hlead : lead k d r ≤ lead K D R := by unfold lead; gcongr
  have hlead0 : 0 ≤ lead k d r := by unfold lead; positivity
  have hlead1 := hlead0.trans hlead
  have hs : selected u r ≤ selected u R := by unfold selected; gcongr
  have hs0 : 0 ≤ selected u r := by unfold selected; positivity
  have hs1 := hs0.trans hs
  have hw : rawWeight u r ≤ rawWeight u R := by unfold rawWeight; gcongr
  have hw0 : 0 ≤ rawWeight u r := by unfold rawWeight; positivity
  have hw1 := hw0.trans hw
  have hm : mPhi q d ≤ mPhi Q D := by unfold mPhi; gcongr
  have hm0 : 0 ≤ mPhi q d := by unfold mPhi; positivity
  have hm1 := hm0.trans hm
  have hn : nn u r k d ≤ nn u R K D := by unfold nn; gcongr
  have hsc : sc u q r d ≤ sc u Q R D := by unfold sc; gcongr
  have hcr : cr u q r d ≤ cr u Q R D := by unfold cr; gcongr
  have ht : total u q r k d ≤ total u Q R K D := by unfold total; gcongr
  have ht0 : 0 ≤ total u q r k d := by unfold total nn sc cr; positivity
  have ht1 := ht0.trans ht
  have hi : inputCorrection u q r ≤ inputCorrection u Q R := by unfold inputCorrection; gcongr
  have hi0 : 0 ≤ inputCorrection u q r := by unfold inputCorrection; positivity
  have hi1 := hi0.trans hi
  constructor
  · unfold op; gcongr
  · unfold row; gcongr

/-- Both displayed manuscript residual constants lie below their rational ceilings,
at the prime itself throughout each selected band. -/
theorem paper_prices (j : Fin 6) {p : ℕ} (hp : pieceStart (piece j) ≤ p) :
    let u : ℝ := coefficient j; let q := 1/(p:ℝ); let r := 1/Real.sqrt (p:ℝ);
    let d := Layer.dMu q; let v := 1/Layer.hm q
    op u q r Layer.kappa d v  ≤  (opPrice j:ℝ) ∧ row u q r Layer.kappa d v  ≤  (rowPrice j:ℝ) := by
  let u : ℝ := coefficient j
  let q := 1/(p:ℝ)
  let r := 1/Real.sqrt (p:ℝ)
  let X : ℝ := Q j
  let R : ℝ := rBound j
  let K : ℝ := kBound
  obtain ⟨hu,_,hp30⟩ := individual_parameters _ (selected_root j)
  obtain ⟨hq0,hq,hr0,_,he⟩ := Layer.qr_of_ge (show (2:ℝ)^30 ≤ p by exact_mod_cast hp30.trans hp)
  have hqX := (ranges j hp).1
  obtain ⟨hR0,hXR,hXmax⟩ := witnesses.2.2 j
  have hR0' : 0 ≤ (rBound j:ℝ) := by exact_mod_cast hR0
  have hXR' : (Q j:ℝ) ≤ (rBound j:ℝ)^2 := by exact_mod_cast hXR
  have hrR : r ≤ R := (abs_le_of_sq_le_sq' (he ▸ hqX.trans hXR') hR0').2
  have hX : X ≤ 1/2^30 := by
    have hh := (Rat.cast_le (K:=ℝ)).2 hXmax
    norm_num at hh ⊢; exact hh
  have hX1 : X<1 := by linarith only [hX]
  have hq1 : q<1 := by linarith only [hq]
  have hV : 1/Layer.hm q ≤ 1/Layer.hm X := one_div_le_one_div_of_le (Layer.hm_pos hX) (Layer.hm_anti hqX)
  have h := monotone (u:=u) (by dsimp only [u]; exact_mod_cast hu) hq0 hr0
    (by unfold Layer.kappa; positivity) (Layer.dMu_nonneg hq0 hq1)
    (by exact one_div_nonneg.mpr (Layer.hm_pos hq).le) hqX hrR kappa_upper (Layer.dMu_mono hq0 hqX hX1) hV
  obtain ⟨a,b'⟩ := endpoints j
  have a' : op u X R K (Layer.dMu X) (1/Layer.hm X)  ≤  (opPrice j:ℝ) := by
    dsimp only [u,X,R,K,Layer.dMu,Layer.hm,op,lead,total,nn,sc,cr,rawWeight,selected,mPhi,b] at a ⊢
    exact_mod_cast a
  have b'' : row u X R K (Layer.dMu X) (1/Layer.hm X)  ≤  (rowPrice j:ℝ) := by
    dsimp only [u,X,R,K,Layer.dMu,Layer.hm,row,total,nn,sc,cr,inputCorrection,lead,rawWeight,selected,mPhi,b] at b' ⊢
    exact_mod_cast b'
  exact ⟨h.1.trans a',h.2.trans b''⟩

/-- Applying the analytic estimates with the resummed formulas at the actual
prime suffices for the rounded residual input in the selected theorem. -/
theorem residualEstimates_of_paper (j : Fin 6) {p : ℕ} [Fact p.Prime] (hp : pieceStart (piece j) ≤ p)
    (h : ∀ (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (f : (L21.Half → ZMod p) → ℝ),
      let μ := L21.cut.halfLaw hn
      let u := coefficient j
      let q := 1/(p:ℝ)
      let r := 1/Real.sqrt (p:ℝ)
      let E := remainder (p:=p) u
      let d := Layer.dMu q
      let v := 1/Layer.hm q
      |kernelForm μ μ E f f| ≤ op (u:ℝ) q r Layer.kappa d v*r*nrm μ f^2 ∧
      (μ.expect f=0 → |kernelForm μ μ E f (fun _ => 1)| ≤ row (u:ℝ) q r Layer.kappa d v*q*nrm μ f)) :
    ResidualEstimates j p := by
  obtain ⟨ho,hr⟩ := paper_prices j hp
  intro hn f
  obtain ⟨a,b⟩ := h hn f
  refine ⟨a.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ho (by positivity)) (sq_nonneg _)),?_⟩
  intro hf
  exact (b hf).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (by positivity)) (nrm_nonneg _ _))

end Prices
end Sarkozy.RecordInduction.MiddleRoot.Tilt.Resummed
