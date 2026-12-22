module

public import Supplement.SelectedUpperRowBounds

/-! Real upper-row inequalities from their directed rational enclosures. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows

open Sarkozy.PartV Sarkozy.BlockRows

private theorem expTail_bound {x X : ℝ} (hx : x ≤ X) (hp : 0 ≤ X) (h1 : X ≤ 1) :
    Real.exp x ≤ 1+expTail X := by
  refine (Real.exp_le_exp.mpr hx).trans ((UpperReference.Cert.exp_le_cubic hp h1).trans_eq ?_)
  unfold expTail; ring

private theorem expTail_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ expTail x := by
  unfold expTail; positivity

/-- Soundness with the original published M, f, h and Young allowance. The
upper and lower endpoints of the reciprocal square root are used on opposite
sides of the final division. -/
theorem Row.sound {X L : ℕ} {s : Scale} {v : Row} {a : CompletionInput} {t : ℚ}
    (hscale : s.Check X L) (hrow : v.Check s a t) :
    UpperRowGate X ((L:ℝ)/Real.log X) a.M a.f a.h v.ell v.marginal v.cF v.cE v.joint t := by
  let n := (L:ℝ)/Real.log X
  let r := (√(X:ℝ))⁻¹
  let N := (s.count:ℝ)
  let R := (s.rhi:ℝ)
  let x := N*(v.ell:ℝ)
  let y := N*(v.marginal:ℝ)^2*R^2
  let z := N*(v.cF:ℝ)*R
  let H := 1+expTail x
  let V := expTail y
  obtain ⟨hn,hnN,hl,hlr,hr⟩ := Scale.sound hscale
  have hr0 : 0 < r := hl.trans_le hlr
  have hR : 0 ≤ R := hr0.le.trans hr
  have hN : 0 ≤ N := hn.trans hnN
  obtain ⟨hℓ,hm,hF,hE,hh,ht,hx,hy,hz,htH,hM,hF1,hE1,hJ,hs,hV,hprice⟩ := hrow
  replace hℓ : 0 ≤ (v.ell:ℝ) := by exact_mod_cast hℓ
  replace hm : 0 ≤ (v.marginal:ℝ) := by exact_mod_cast hm
  replace hF : 0 ≤ (v.cF:ℝ) := by exact_mod_cast hF
  replace hE : 0 ≤ (v.cE:ℝ) := by exact_mod_cast hE
  replace ht : 0 < (t:ℝ) := by exact_mod_cast ht
  replace hh : 0 ≤ (a.h:ℝ) := by exact_mod_cast hh
  replace hs : 0 ≤ (v.sqrtV:ℝ) := by exact_mod_cast hs
  have hx' : Real.exp (n*v.ell) ≤ H := expTail_bound
    (mul_le_mul_of_nonneg_right hnN hℓ) (mul_nonneg hN hℓ)
    (by dsimp [x,N]; exact_mod_cast hx)
  have hy' : Real.exp (n*(v.marginal:ℝ)^2*r^2)-1 ≤ V := by
    apply sub_le_iff_le_add.mpr
    rw [add_comm]
    exact expTail_bound (mul_le_mul (mul_le_mul_of_nonneg_right hnN (sq_nonneg _))
      (pow_le_pow_left₀ hr0.le hr 2) (sq_nonneg _) (mul_nonneg hN (sq_nonneg _)))
      (mul_nonneg (mul_nonneg hN (sq_nonneg _)) (sq_nonneg _))
      (by dsimp [y,N,R]; exact_mod_cast hy)
  have hz' : Real.exp (n*(v.cF:ℝ)*r)-1 ≤ expTail z := by
    apply sub_le_iff_le_add.mpr
    rw [add_comm]
    exact expTail_bound (mul_le_mul (mul_le_mul_of_nonneg_right hnN hF) hr hr0.le (mul_nonneg hN hF))
      (mul_nonneg (mul_nonneg hN hF) hR) (by dsimp [z,N,R]; exact_mod_cast hz)
  have heH := (Rat.cast_le (K:=ℝ)).mpr htH
  have heM := (Rat.cast_le (K:=ℝ)).mpr hM
  have heV := (Rat.cast_le (K:=ℝ)).mpr hV
  have heP := (Rat.cast_le (K:=ℝ)).mpr hprice
  simp only [expTail] at heH heM heV heP
  push_cast at heH heM heV heP
  change (t:ℝ)*H ≤ 1 at heH
  change H+(t:ℝ) ≤ (a.M:ℝ) at heM
  change V ≤ (v.sqrtV:ℝ)^2 at heV
  change H*(max ((v.joint:ℝ)-a.h) 0*R+(2*(v.sqrtV:ℝ)+V)*expTail z)+
    (H+H^2/(t:ℝ))*V ≤ (a.f:ℝ)*(s.rlo:ℝ) at heP
  have hall : 0 ≤ Real.exp (n*(v.marginal:ℝ)^2*r^2)-1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (mul_nonneg hn (sq_nonneg _)) (sq_nonneg _)))
  let D := Real.exp (n*(v.marginal:ℝ)^2*r^2)-1
  have hV0 : 0 ≤ V := hall.trans hy'
  have hs' : √D ≤ (v.sqrtV:ℝ) := (Real.sqrt_le_iff).mpr ⟨hs,hy'.trans heV⟩
  have hZ0 : 0 ≤ Real.exp (n*(v.cF:ℝ)*r)-1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (mul_nonneg hn hF) hr0.le))
  have hH0 := (Real.exp_pos _).le.trans hx'
  have hF0 : 0 ≤ (a.f:ℝ) := by
    have hK := (le_max_right ((v.joint:ℝ)-a.h) 0)
    have hz0 := hZ0.trans hz'
    have Hn : 0 ≤ H*(max ((v.joint:ℝ)-a.h) 0*R+(2*(v.sqrtV:ℝ)+V)*expTail z)+
        (H+H^2/(t:ℝ))*V := by positivity
    exact nonneg_of_mul_nonneg_left (Hn.trans heP) hl
  refine ⟨hℓ,hm,hF,hE,hh,ht,?_,(add_le_add_left hx' _).trans heM,?_,?_,?_,?_⟩
  · rw [←one_div,le_div_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hx' ht.le).trans heH
  · exact (mul_le_mul_of_nonneg_left hr hF).trans_lt (by exact_mod_cast hF1)
  · exact (mul_le_mul_of_nonneg_left hr hE).trans_lt (by exact_mod_cast hE1)
  · exact (mul_le_mul_of_nonneg_left hr (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
      (by exact_mod_cast hJ)
  · apply (div_le_iff₀ hr0).mpr
    change Real.exp (n*(v.ell:ℝ))*(max ((v.joint:ℝ)-a.h) 0*r+
        (2*√D+(√D)^2)*(Real.exp (n*(v.cF:ℝ)*r)-1))+
      (Real.exp (n*(v.ell:ℝ))+(Real.exp (n*(v.ell:ℝ)))^2/(t:ℝ))*(√D)^2 ≤ (a.f:ℝ)*r
    rw [Real.sq_sqrt hall]
    apply le_trans _ (heP.trans (mul_le_mul_of_nonneg_left hlr hF0))
    refine add_le_add (mul_le_mul hx' (add_le_add
      (mul_le_mul_of_nonneg_left hr (le_max_right _ _))
      (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hs' (by norm_num)) hy') hz' hZ0
        (add_nonneg (mul_nonneg (by norm_num) hs) hV0))) (by positivity) hH0)
      (mul_le_mul (add_le_add hx' (div_le_div_of_nonneg_right (pow_le_pow_left₀
        (Real.exp_pos _).le hx' 2) ht.le)) hy' hall (add_nonneg hH0 (div_nonneg (sq_nonneg _) ht.le)))

end Sarkozy.RecordInduction.UpperPrime.JointRows
