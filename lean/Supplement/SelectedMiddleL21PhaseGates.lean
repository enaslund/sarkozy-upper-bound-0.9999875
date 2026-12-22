module

public import Supplement.SelectedMiddleL21Extension
public import Supplement.SelectedMiddleL21GramScalars
public import Supplement.MiddleRootGates

/-! The actual coupling price of the L21 phase matrix fits the signed
six-by-six tests at each of the twenty-six uniform thresholds. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L21.Phase
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.Cx
open Sarkozy.MiddlePrimeInputs Sarkozy.MiddleCertificates

private abbrev idx (j : Fin 26) : Fin 33 := ⟨j.val,j.isLt.trans (by decide)⟩

/-- The earlier supplemental rounding guard enlarges the recorded negative
cap. Transfer this amount from the perpendicular allowance into the
coupling allowance to recover the original selected constants. -/
def adjustedC (i : Fin 33) : ℚ := cbar .l21 i - 1/3000

/-- The compensating multiple of the test parameter leaves every tested
quadratic form exactly unchanged. -/
def adjustedB (i : Fin 33) : ℚ := etaB .l21 i - tau .l21 i/3000

private theorem gates : ∀ j : Fin 26, let i := idx j
    2600*rUp i + 3*epsV .l21 i + 2*(1733/1000)*etaQ .l21 i ≤ adjustedB i ∧
    800*rUp i ≤ adjustedC i ∧ (adjustedC i + tau .l21 i)/(1-epsV .l21 i) ≤ (params i .layer).g := by
  unfold adjustedB adjustedC etaB
  decide +kernel

private theorem radius_start (i : Fin 33) {p : ℕ} (hp : pieceStart i ≤ p) : rp p ≤ (rUp i:ℝ) :=
  (inv_anti₀ (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < pieceStart i by have := pieceStart_ge i; omega)))
    (Real.sqrt_le_sqrt (by exact_mod_cast hp))).trans (inv_sqrt_le_of_sq (rUp_ok i).1 (rUp_ok i).2)

theorem eps_small {p : ℕ} (hp : 2^24 ≤ p) : 767/(p:ℝ) ≤ 1/1000 := by
  have hP : (16777216:ℝ) ≤ p := by exact_mod_cast hp
  rw [div_le_iff₀ (by linarith only [hP])]; linarith only [hP]

theorem perp_gate (i : Fin 33) (hi : i.val<26) {p : ℕ} (hp : pieceStart i ≤ p) :
    (515/(p:ℝ)+240/p)/(1-767/p)+((515/(p:ℝ)+240/p)/(1-767/p))^2 ≤ adjustedC i * rp p := by
  have hp24 := (pieceStart_ge i).trans hp
  obtain ⟨hr,hm,hs,hq⟩ := radius hp24
  let r := rp p
  have hε := eps_small hp24
  have hn : (515/(p:ℝ)+240/p)/(1-767/p) ≤ 760*r^2 := by
    rw [div_le_iff₀ (by linarith only [hε])]
    have hd := mul_le_mul_of_nonneg_left (show (999/1000:ℝ) ≤ 1-767/(p:ℝ) by linarith only [hε]) (show 0≤760*r^2 by positivity)
    rw [show 515/(p:ℝ)+240/p = 755*r^2 by dsimp only [r]; rw [hs]; ring]
    nlinarith only [hd,sq_nonneg r]
  have hn0 : 0≤(515/(p:ℝ)+240/p)/(1-767/p) := div_nonneg (by positivity) (by linarith only [hε])
  have hmax : r^2 ≤ (1/4096:ℝ)^2 := by exact pow_le_pow_left₀ hr.le hm 2
  have htab : (800:ℝ)*rUp i ≤ adjustedC i := by exact_mod_cast (gates ⟨i.val,hi⟩).2.1
  have hc : 800*r ≤ adjustedC i := (mul_le_mul_of_nonneg_left (radius_start i hp) (by norm_num)).trans htab
  have h := mul_le_mul_of_nonneg_right hc hr.le
  have h4 := mul_le_mul_of_nonneg_right hmax (sq_nonneg r)
  have hb := pow_le_pow_left₀ hn0 hn 2
  change _ ≤ _*r
  nlinarith only [h,h4,hb,hn,sq_nonneg r]

theorem full_nonneg {p : ℕ} [Fact p.Prime] (hp : 2^24 ≤ p) : 0≤fullRatio p := by
  unfold fullRatio
  apply div_nonneg (mul_nonneg (by positivity) (prod_nonneg fun j _ =>
    div_nonneg (add_nonneg (Nat.cast_nonneg _) (softError_nonneg _ _)) (by positivity)))
  exact mul_nonneg (by linarith only [eps_small hp]) (prod_nonneg fun j _ => le_max_left _ _)

theorem pivot_theta {p : ℕ} [Fact p.Prime] (hp : 2^24 ≤ p) (j : Half) :
    (fullRatio p * D.Rcut (fun t => TraceMixing.coarseErr (Fintype.card (ZMod p)) t 12)) *
      (2^nbrCount D.halfGraph (univ.erase j) j/(1-err p (nbrCount D.halfGraph (univ.erase j) j)))-1 ≤ (3:ℝ)^2 := by
  obtain ⟨hr,hm,hs,hq⟩ := radius hp
  have hd : ∀ j : Half,nbrCount D.halfGraph (univ.erase j) j=2 := by decide +kernel
  rw [ZMod.card,hd]
  have hR : fullRatio p ≤ 101/100 := by linarith only [full_price hp,hm]
  have hP : (0:ℝ) < p := by exact_mod_cast (show 0<p by omega)
  have h4 : TraceMixing.coarseErr p 4 12 ≤ 1/200 := by
    have he : TraceMixing.coarseErr p 4 12 = 17*rp p+192*rp p^2 := by
      unfold TraceMixing.coarseErr; rw [hs]; norm_num [rp]; ring
    rw [he]; linarith only [hq,hm]
  have ht : ∀ j, D.tdeg j ≤ 4 := by decide +kernel
  have hRc : D.Rcut (fun t => TraceMixing.coarseErr p t 12) ≤ 2 := by
    let e := fun i => TraceMixing.coarseErr p (D.tdeg i) 12
    have hu i : e i ≤ 1/200 := (TraceMixing.coarseErr_mono hP (ht i) le_rfl).trans h4
    have hn i : 0 ≤ e i := TraceMixing.coarseErr_nonneg hP _ _
    have hprod : D.Rcut (fun t => TraceMixing.coarseErr p t 12) ≤ ∏ _ : Fin D.cut.half.card,(201/199:ℝ) := by
      apply prod_le_prod₀
      · intro i _; exact div_nonneg (by linarith only [hn i]) (by linarith only [hu i])
      · intro i _; change (1+e i)/(1-e i)≤_; rw [div_le_iff₀ (by linarith only [hu i])]; linarith only [hu i]
    exact hprod.trans (by rw [prod_const,card_univ,Fintype.card_fin,show D.cut.half.card=6 by decide +kernel]; norm_num)
  have he : err p 2 ≤ 1/1000 := by linarith only [(errors hp).2.1,hm]
  have hfrac : (2:ℝ)^2/(1-err p 2) ≤ 41/10 := by rw [div_le_iff₀ (by linarith only [he])]; linarith only [he]
  have hmul := mul_le_mul hR hRc (by
    apply prod_nonneg; intro i _; exact div_nonneg (by linarith only [TraceMixing.coarseErr_nonneg hP (D.tdeg i) 12])
      (by have h := (TraceMixing.coarseErr_mono hP (ht i) (le_refl 12)).trans h4; linarith only [h])) (by norm_num)
  have price := mul_le_mul hmul hfrac (div_nonneg (by norm_num) (by linarith only [he])) (by norm_num)
  linarith only [price]

theorem etaB_gate (i : Fin 33) (hi : i.val<26) {p : ℕ} [Fact p.Prime] (h3 : p%4=3) (hp : pieceStart i ≤ p) (nc : ℝ) :
    etaBcx p (fullRatio p) 4 (968*rp p) 3 54 ((300*rp p)^2) 4 1 nc
      (epsV .l21 i) (Real.sqrt 3) (etaQ .l21 i) ≤ adjustedB i := by
  let r := rp p
  let X := fullRatio p * p / ((p:ℝ)-1)
  obtain ⟨hr,hm,hs,hq⟩ := radius ((pieceStart_ge i).trans hp)
  have hP : (16777216:ℝ) ≤ p := by exact_mod_cast (pieceStart_ge i).trans hp
  have hpos : (0:ℝ)<p := by linarith only [hP]
  have hf := full_price ((pieceStart_ge i).trans hp)
  have hfac : (p:ℝ)/(p-1) ≤ 1+2*r^2 := by
    dsimp only [r]; rw [hs,div_le_iff₀ (by linarith only [hP])]
    field_simp
    linarith only [hP]
  have hX : X ≤ 1+28*r := by
    have h := mul_le_mul hf hfac (div_nonneg hpos.le (by linarith only [hP])) (by linarith only [hr] : 0≤1+27*rp p)
    change _ ≤ (1+27*r)*(1+2*r^2) at h
    dsimp only [X]; rw [mul_div_assoc]
    have hcube := mul_le_mul_of_nonneg_left (show r ≤ 1/4096 from hm) (sq_nonneg r)
    nlinarith only [h,hq,hcube,hr]
  have hX0 : 0 ≤ X := div_nonneg (mul_nonneg (full_nonneg ((pieceStart_ge i).trans hp)) hpos.le) (by linarith only [hP])
  have hX1 : X ≤ 101/100 := by linarith only [hX,hm]
  have hΓ : Real.sqrt ((300*r)^2*(4+968*r)) ≤ 630*r := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith only [hr],?_⟩
    have h1 := mul_le_mul_of_nonneg_left (show 4+968*r≤(21/10:ℝ)^2 by linarith only [hm]) (sq_nonneg (300*r))
    nlinarith only [h1]
  have hbody : 968*r + r*3*54 + (2*Real.sqrt ((300*r)^2*(4+968*r))+(300*r)^2) ≤ 2412*r := by
    nlinarith only [hΓ,hq,hr]
  have hterm := mul_le_mul hX1 hbody (by positivity) (by norm_num)
  have htQ : 2600*rUp i +3*epsV .l21 i+2*(1733/1000)*etaQ .l21 i ≤ adjustedB i := (gates ⟨i.val,hi⟩).1
  have ht := Rat.cast_le (K:=ℝ).mpr htQ
  push_cast at ht
  have hQ : 0 ≤ (etaQ .l21 i : ℝ) := by exact_mod_cast etaQ_nonneg .l21 i
  have hQ' := mul_le_mul_of_nonneg_right (show Real.sqrt 3 ≤ (1733/1000:ℝ) by
    apply Real.sqrt_le_iff.mpr; norm_num) hQ
  unfold etaBcx
  rw [h3,ite_eq_right_iff.mpr (fun h => False.elim (show False by norm_num at h)),zero_mul,zero_mul,add_zero,Real.sq_sqrt (by norm_num)]
  change (X-1)*4+X*(968*r+r*3*54+(2*Real.sqrt ((300*r)^2*(4+968*r))+(300*r)^2))+
    (epsV .l21 i:ℝ)*3+2*Real.sqrt 3*(etaQ .l21 i:ℝ)≤_
  apply le_trans _ ht
  nlinarith only [hterm,hX,hQ',radius_start i hp,hr]

theorem selected_g (i : Fin 33) (hi : i.val<26) :
    ((adjustedC i:ℝ)+tau .l21 i)/(1-epsV .l21 i) ≤ (params i .layer).g := by
  exact_mod_cast (gates ⟨i.val,hi⟩).2.2

end Sarkozy.RecordInduction.MiddleRoot.L21.Phase
