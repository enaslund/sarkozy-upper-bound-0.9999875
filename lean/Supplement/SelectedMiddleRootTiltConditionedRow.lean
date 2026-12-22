module

public import Supplement.SelectedMiddleRootTiltRejectedRows

/-! The complete induced one-component row bound. The raw product-law row,
the squared-score error, and every rejected input are evaluated on the same
physical chart before division by its exact conditioning probability. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.Peyre
open Resummed.Prices
variable {p : ℕ} [Fact p.Prime]

private theorem cond_norm {X : Type*} [Fintype X] (μ : FiniteLaw X) (G : X → Prop)
    (hP : 0<prob μ G) {a : ℝ} (ha : 0<a) (h : a≤prob μ G) (v : X → ℝ) :
    nrm (condLaw μ G hP) v≤(1/a)*nrm μ v := by
  apply nrm_le_of_sq_le _ _ (by positivity)
  rw [nrm_sq_expect,nrm_sq_expect,expect_condLaw]
  have e := μ.expect_mono (fun x => show ind G x*v x^2 ≤ v x^2 by
    by_cases hg : G x <;> simp [hg,ind,sq_nonneg])
  apply (div_le_div_of_nonneg_right e hP.le).trans
  have h1 := h.trans (prob_le_one' μ G)
  have hd : a^2≤prob μ G := (show a^2≤a by nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr h1)]).trans h
  have hi : 1/prob μ G ≤ (1/a)^2 := by
    rw [div_pow,one_pow]; exact one_div_le_one_div_of_le (sq_pos_of_pos ha) hd
  calc
    _ = (1/prob μ G)*μ.expect (fun x => v x^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hi (μ.expect_nonneg fun _=>sq_nonneg _)

/-- The full row estimate holds even for tests with nonzero mean. -/
theorem one_row (hp30 : 2^30≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (j : Fin 3) (u : ℝ) (hu : 0≤u)
    (f : Chart (ZMod p) → ℝ) :
    let ν := L21.cut.halfLaw hn
    |kernelForm ν ν (oneComponent u j) f (fun _=>1)|≤
      Resummed.oneRowPrice u (1/(p:ℝ)) (1/Real.sqrt (p:ℝ))*nrm ν f := by
  let nh := L21.cut.half_nonempty hn
  let μ := softLaw nh
  let ν := L21.cut.halfLaw hn
  let q := 1/(p:ℝ)
  let r := 1/Real.sqrt (p:ℝ)
  let a := Layer.hm q
  let P := prob μ good
  obtain ⟨hP,hν,hgate⟩ := physical_half (by omega : 9<p) hn
  have hP0 : 0<P := hP
  have hqr := Layer.qr_of_ge (show (2:ℝ)^30≤p by exact_mod_cast hp30)
  have hq : 0≤q := hqr.1
  have hr : 0≤r := hqr.2.2.1
  have hd := Layer.dMu_nonneg hq (hqr.2.1.trans_lt (by norm_num : (1:ℝ)/2^30<1))
  have hapos : 0<a := Layer.hm_pos hqr.2.1
  let K := oneComponent (p:=p) u j
  let B := baseRow nh
  let D (x : Chart (ZMod p)) := μ.expect (fun y => if good y then 0 else K x y)
  let E (x : Chart (ZMod p)) := μ.expect (K x)-(1+u^2)*B x-D x
  let d := (910*u^2+inputCorrection u q r)*q
  have hi : 0 ≤ inputCorrection u q r := by unfold inputCorrection rawWeight selected; positivity
  have hd0 : 0≤d := by unfold d; positivity
  have point (x : Chart (ZMod p)) (hx : good x) : |E x|≤d := by
    have dd : |D x| ≤ inputCorrection u q r*q := by
      apply (μ.abs_expect_le _).trans
      have e (y : Chart (ZMod p)) : |if good y then 0 else K x y|=if good y then 0 else |K x y| := by split <;> simp
      rw [μ.expect_congr e]
      exact rejected_row h3 w nh j u hu x hx
    exact (abs_sub _ _).trans ((add_le_add (soft_row h3 w nh j u x hx) dd).trans_eq (by unfold d q r; ring))
  have nE : nrm ν E≤d := by
    apply (abs_le_of_sq_le_sq' _ hd0).2
    rw [nrm_sq_expect]
    apply (Peyre.expect_mono_ae ν fun x hx => show E x^2≤d^2 from ?_).trans_eq (ν.expect_const _)
    have hg : good x := by
      by_contra hb
      exact hx (by change (if good x then _ else 0)=0;rw [ite_eq_right hb])
    exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (point x hg) 2)
  have b0 : 0≤b (Layer.dMu q) := by unfold b; positivity
  have nB : nrm ν B≤(1/a)*(2*b (Layer.dMu q)*q) := by
    change nrm (L21.cut.halfLaw hn) B≤_
    rw [hν]
    exact (cond_norm μ good hP hapos hgate B).trans (mul_le_mul_of_nonneg_left (base_row_norm h3 nh) (by positivity))
  have row (x : Chart (ZMod p)) : ν.expect (K x)=((1+u^2)*B x+E x)/P := by
    change (L21.cut.halfLaw hn).expect (K x)=_
    rw [hν,expect_condLaw]
    congr 1
    change μ.expect (fun y => ind good y*K x y)= (1+u^2)*B x+(μ.expect (K x)-(1+u^2)*B x-D x)
    rw [show (1+u^2)*B x+(μ.expect (K x)-(1+u^2)*B x-D x)=μ.expect (K x)-D x by ring]
    unfold D
    rw [←FiniteLaw.expect_sub]
    apply μ.expect_congr;intro y
    by_cases hg : good y <;> simp [hg,ind]
  have pol : 0≤1+u^2 := by positivity
  have form : kernelForm ν ν K f (fun _=>1)=((1+u^2)*ip ν f B+ip ν f E)/P := by
    rw [kernelForm_apply]
    simp only [mul_one,row]
    unfold ip
    rw [←FiniteLaw.expect_const_mul,←FiniteLaw.expect_add,←expect_div_const]
    exact ν.expect_congr fun x => by ring
  change |kernelForm ν ν K f _|≤_
  rw [form,abs_div,abs_of_pos hP0]
  have n0 := nrm_nonneg ν f
  have ipB := (abs_ip_le ν f B).trans (mul_le_mul_of_nonneg_left nB n0)
  have ipE := (abs_ip_le ν f E).trans (mul_le_mul_of_nonneg_left nE n0)
  have top := (abs_add_le ((1+u^2)*ip ν f B) (ip ν f E)).trans
    (add_le_add (show |(1+u^2)*ip ν f B|≤(1+u^2)*(nrm ν f*((1/a)*(2*b (Layer.dMu q)*q))) by
      rw [abs_mul,abs_of_nonneg pol];exact mul_le_mul_of_nonneg_left ipB pol) ipE)
  apply (div_le_div_of_nonneg_right top hP0.le).trans
  apply (div_le_div_of_nonneg_left (by positivity) hapos hgate).trans_eq
  unfold Resummed.oneRowPrice d
  unfold a q r; ring

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
