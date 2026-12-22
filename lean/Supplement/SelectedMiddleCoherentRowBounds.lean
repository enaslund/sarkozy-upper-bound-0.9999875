module

public import Supplement.SelectedMiddleCoherentTraceRow

/-! The numerical row estimates for the pure and mixed coherent traces.
A mixed trace can use a core mark or a private mark as an exception,
but an internally injective half cannot use both at the same location. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.PositiveRoots Sarkozy.SpectralC.TwoLabel Sarkozy.Labellings
open Sarkozy.Recentering Sarkozy.SpectralD CoreFibre PairTransform
open Sarkozy.PartV.CoherentDictionary Sarkozy.PositiveRoots.CoherentFrame
open Protected.PrivatePin (fullLaw)
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem pure_formula (S : Support) (l : privateSupport true S=∅) (h : privateSupport false S=∅) (x : Full p) :
    traceRow S x=Real.sqrt p*(rmass x.1*rawStarMap (coreSupport true S) (coreMoment (coreSupport false S) x.2) x.1.val) := by
  have e (z : ZMod p) : privateMoment (privMode S) x.1 z=rmass x.1 := by
    simp [privMode,h,twoMode,privateMoment,factors,rmass]
  rw [trace_row,rawStarMap]
  congr 1
  rw [←FiniteLaw.expect_const_mul]
  apply (fieldLaw p).expect_congr; intro z
  simp [integrand,e,l,twoMode,factors]; ring

theorem pure_row (hp : 2^45 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (sc : Support×ℚ) (hsc : sc∈dictionary39) (hc : pureCore sc.1=true) :
    nrm (fullLaw p) (traceRow sc.1) ≤ 8*rad p := by
  let S := sc.1
  have T := classes sc hsc
  simp only [hc,ite_true] at T
  obtain ⟨hS,_,hl,hr,hn⟩ := T
  let f (s : PairT (ZMod p)) := coreMoment (coreSupport false S) s
  have r0 : 0<rad p := rad_pos
  have m (C : CoreT (ZMod p)) : |rmass C| ≤ 101/100 := by
    have H := rowMass_abs (by omega : 2^30 ≤ p) h3 w C
    change |rmass C| ≤ 1+23*rad p at H
    exact H.trans (by linarith only [rad_small hp])
  have single (s : PairT (ZMod p)) : nrm coreLaw (fun C => traceRow S (C,s)) ≤ 8*rad p := by
    have E := core_rawStar_map_sq h3 (by omega) (coreSupport true S) hS (f s)
    have H : nrm coreLaw (fun C : CoreT (ZMod p) => rawStarMap (coreSupport true S) (f s) C.val) ≤
        coreStarPrice p (coreSupport true S)*nrm (fieldLaw p) (f s) := by
      apply (abs_le_of_sq_le_sq' _ (mul_nonneg (coreStarPrice_nonneg _) (nrm_nonneg _ _))).2
      rw [nrm_sq_expect,mul_pow]; exact E
    have HH := H.trans (mul_le_mul (star_cost hp _) (pure_feature_norm hp h3 w S hn s) (nrm_nonneg _ _) (by positivity))
    simp only [pure_formula S hl hr,nrm_smul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have F := nrm_mul_le coreLaw (rmass (F:=ZMod p)) (fun C : CoreT (ZMod p) => rawStarMap (coreSupport true S) (f s) C.val) (by norm_num : (0:ℝ) ≤ 101/100) m
    apply (mul_le_mul_of_nonneg_left (F.trans (mul_le_mul_of_nonneg_left HH (by norm_num))) (Real.sqrt_nonneg _)).trans
    calc Real.sqrt p*((101/100)*((5*rad p)*(144/100*rad p))) =
          (Real.sqrt p*rad p)*(101/100*5*(144/100))*rad p := by ring
         _ ≤ _ := by rw [rad_sqrt]; linarith only [r0]
  apply (abs_le_of_sq_le_sq' _ (by positivity)).2
  rw [nrm_sq_expect,fullLaw,FiniteLaw.expect_product,Cuts.expect_comm]
  apply pairLaw.expect_le_const; intro s
  simpa only [nrm_sq_expect] using pow_le_pow_left₀ (nrm_nonneg _ _) (single s) 2

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
private theorem exceptional_average (A : Finset (ZMod p)) (hA : A.card ≤ 6) (f : ZMod p→ℝ) {b c : ℝ}
    (b0 : 0 ≤ b) (c0 : 0 ≤ c) (one : ∀ z∈A,|f z| ≤ b) (two : ∀ z∉A,|f z| ≤ c) :
    |(fieldLaw p).expect f| ≤ 6*(p:ℝ)⁻¹*b+c := by
  apply ((fieldLaw p).abs_expect_le _).trans
  have h (z : ZMod p) : |f z| ≤ (if z∈A then b else 0)+c := by
    by_cases hz : z∈A
    · exact (one z hz).trans (by simp [hz,c0])
    · simpa [hz] using two z hz
  apply ((fieldLaw p).expect_mono h).trans
  rw [FiniteLaw.expect_add,FiniteLaw.expect_const,fieldLaw,FiniteLaw.expect_uniform,ZMod.card]
  simp only [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,div_eq_mul_inv]
  have hb := mul_le_mul_of_nonneg_right (show (A.card:ℝ) ≤ 6 by exact_mod_cast hA) b0
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ (p:ℝ)⁻¹ by positivity)]

theorem mixed_row (hp : 2^45 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (sc : Support×ℚ) (hsc : sc∈dictionary39) (hc : pureCore sc.1=false) (x : Full p) (hx : Avoid x) :
    |traceRow sc.1 x| ≤ rad p := by
  let S := sc.1
  let u := coreMode S
  let v := privMode S
  let r := rad p
  have r0 : 0<r := rad_pos
  have rs : r ≤ 1/5000000 := rad_small hp
  have T := classes sc hsc
  simp only [hc,Bool.false_eq_true,ite_false] at T
  obtain ⟨_,_,hu,hv,hw⟩ := T
  change 0<strength u at hu
  change 0<strength v at hv
  change strength u=2 ∨ strength v=2 at hw
  let A := univ.image x.1.val
  let B : Finset (ZMod p) := {x.2.val.1,x.2.val.2}
  have disj (z : ZMod p) (ha : z∈A) : ¬hits x.2.val z := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact fun h => h.elim (hx.1 i) (hx.2 i)
  have ca (z : ZMod p) : |coreMoment (coreSupport false S) x.2 z| ≤ 101/100 := core_abs hp h3 w _ _ _
  have pa (z : ZMod p) : |privateMoment v x.1 z| ≤ 101/100 := private_abs hp h3 w _ _ _
  have co (z : ZMod p) (hz : ¬hits x.2.val z) := core_off_trace hp h3 w S hu x.2 z hz
  have po (z : ZMod p) (hz : z∉A) := private_off hp h3 w v hv x.1 z hz
  have lo (z : ZMod p) : |integrand S x z| ≤ |coreMoment (coreSupport false S) x.2 z| * |privateMoment v x.1 z| := by
    simp only [integrand,abs_mul]
    have h := mul_le_mul (abs_prod_chiRe_le (coreSupport true S) x.1.val z) (factors_abs (twoMode (privateSupport true S)) x.2.val z) (abs_nonneg _) (by norm_num)
    calc _ ≤ ((1:ℝ)*1)*|coreMoment (coreSupport false S) x.2 z| * |privateMoment v x.1 z| :=
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (abs_nonneg _)) (abs_nonneg _)
         _ = _ := by ring
  have C0 : 0 ≤ corePrice u p := by unfold corePrice; split <;> positivity [r0]
  have P0 : 0 ≤ privatePrice v p := by unfold privatePrice; split <;> positivity [r0]
  have r2 := mul_le_mul_of_nonneg_left rs r0.le
  have c1 : corePrice u p ≤ 600*r := by unfold corePrice; split <;> change _ ≤ 600*rad p <;> nlinarith only [r2,r0.le]
  have p1 : privatePrice v p ≤ 33*r := by unfold privatePrice; split <;> change _ ≤ 33*rad p <;> nlinarith only [r2,r0.le]
  have ordinary : corePrice u p*privatePrice v p ≤ 700000*r^3 := by
    rcases hw with h|h
    · rw [corePrice,ite_eq_left h]
      exact (mul_le_mul_of_nonneg_left p1 (by positivity)).trans (by dsimp only [r]; nlinarith only [pow_nonneg (rad_pos (p:=p)).le 3])
    · rw [privatePrice,ite_eq_left h]
      exact (mul_le_mul_of_nonneg_right c1 (by positivity)).trans (by dsimp only [r]; nlinarith only [pow_nonneg (rad_pos (p:=p)).le 3])
  have marked (z : ZMod p) (_ : z∈A∪B) : |integrand S x z| ≤ 610*r := by
    apply (lo z).trans
    by_cases ha : z∈A
    · have one := (co z (disj z ha)).trans c1
      exact (mul_le_mul one (pa z) (abs_nonneg _) (by positivity)).trans (by linarith only [r0])
    · have one := (po z ha).trans p1
      exact (mul_le_mul (ca z) one (abs_nonneg _) (by norm_num)).trans (by linarith only [r0])
  have away (z : ZMod p) (hz : z∉A∪B) : |integrand S x z| ≤ 700000*r^3 := by
    have hn := not_or.mp (fun h => hz (mem_union.mpr h))
    have H := co z (fun h => hn.2 ((hits_finset x.2 z).mpr h))
    exact (lo z).trans ((mul_le_mul H (po z hn.1) (abs_nonneg _) C0).trans ordinary)
  have card : (A∪B).card ≤ 6 := (card_union_le A B).trans (Nat.add_le_add (card_image_le.trans (by decide : Fintype.card (Fin 4) ≤ 4)) card_le_two)
  have E := exceptional_average (A∪B) card (integrand S x) (b:=610*r) (c:=700000*r^3) (by positivity) (by positivity) marked away
  rw [trace_row,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left E (Real.sqrt_nonneg _)).trans
  rw [rad_sq]
  calc Real.sqrt p*(6*rad p^2*(610*r)+700000*r^3) = (Real.sqrt p*rad p)*(703660*r^2) := by dsimp only [r]; ring
       _ ≤ r := by rw [rad_sqrt]; nlinarith only [r2,r0.le]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
