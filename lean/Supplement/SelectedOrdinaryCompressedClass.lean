module

public import Supplement.SelectedOrdinaryCompressedPrices

/-! A certified cylinder bounds the sum of its actual pinned nonstar kernels
on the injective law. The factor 2.6 converts its integer price to a price over p. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.JointRows Sarkozy.Labellings Sarkozy.FiveType
variable {p : ℕ} [Fact p.Prime]

theorem class_price (d : Bool) (hp : 10^14≤p) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (M : Finset (ZMod p)) (hz : M.card≤12) (pin : I→ZMod p→ℤ)
    (hs : ∀i t,pin i t=0 ∨ pin i t=1 ∨ pin i t= -1)
    (hm : ∀i t,pin i t≠0 → t∈M) (hd : ∀i,pinCount pin i≤4)
    (μ : FiniteLaw (Flat p)) (hμ : ∀x,μ.weight x=if x∈pinLab M pin then ((pinLab M pin).card:ℝ)⁻¹ else 0)
    (c : Code) (hc : c∈codes (Coll.pairSet (matrix d)))
    (cls0 : IsClassDatum (Coll.pairSet (matrix d)) (cert (Coll.pairSet (matrix d)) c)) :
    let X := Coll.pairSet (matrix d)
    let D := cert X c
    FormBound μ (fun x y=>∑S∈cls X D.1 D.2,∏e∈S,chiPair (matrix d) e x y)
      ((13/5)*(fee X c:ℝ)*(√(p:ℝ))⁻¹^2) := by
  classical
  intro X D
  let s := matrix d
  let w := wit c
  let V := witV w
  let W := witW w
  let Fr := free X c
  let k := cyc D.1 w
  let m := excess X c
  let r := (√(p:ℝ))⁻¹
  have hw : IsWitness X D.1 D.2 w := witness X hc
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have hX (e : Edge) (he : e∈X) : s e.1 e.2≠0 := (mem_filter.mp he).2
  have hFr (e : Edge) (he : e∈Fr) := hX e (mem_sdiff.mp he).1
  have hP (e : Edge) (he : e∈D.1) := hX e (cls0.1 he)
  have he := count_four hp hz
  have ep : ePin (Fintype.card (ZMod p)) 12 M.card 4<1 := by rw [ZMod.card];exact he.trans_lt (by norm_num)
  have hk := rect hw (by omega : p≠2) h4 s (sign_pm_of_ne_zero (signs d) hP)
  have hk' : Influence.OpBound (injTuples (ZMod p) V) (injTuples (ZMod p) W) (rectKer s D.1 V W)
    ((k:ℝ)*√(Fintype.card (ZMod p):ℝ)^2) := by simpa only [ZMod.card] using hk
  have cv (e : Edge) : (e.1∈V ∧ e.2∈W) ∨ e.1∈univ\V ∨ e.2∈univ\W := by
    by_cases x : e.1∈V <;> by_cases y : e.2∈W <;> simp [x,y]
  have cf (e : Edge) (ee : e∈Fr) : e.1∈univ\V ∨ e.2∈univ\W := by
    rcases cv e with both|z
    · obtain ⟨i,_,hi⟩:=mem_image.mp both.1
      obtain ⟨j,_,hj⟩:=mem_image.mp both.2
      exact False.elim ((mem_sdiff.mp ee).2 (mem_union.mpr (hw.decided e (mem_sdiff.mp ee).1 ⟨i,hi⟩ ⟨j,hj⟩)))
    · exact z
  have hV : V.card=2 := by unfold V witV;rw [card_image_of_injective _ hw.injective_fst,card_univ,Fintype.card_fin]
  have hWc : W.card=2 := by unfold W witW;rw [card_image_of_injective _ hw.injective_snd,card_univ,Fintype.card_fin]
  have weight (T : Finset I) (hT : T.card=2) : ∑i∈T,pinCount pin i≤8 := by
    calc _ ≤ ∑_i∈T,4 := sum_le_sum fun i _=>hd i
         _ = 8 := by simp [hT]
  have q := Nat.add_le_add (weight V hV) (weight W hWc)
  let F := peFactor p 12 M.card 4 pin Fr V W (univ\V) (univ\W)
  have Fbound : F≤(1001/1000:ℝ)^24 := factor d hp hz pin hd Fr hFr V W
  have Fpos : 0≤F := by
    unfold F peFactor
    repeat' apply mul_nonneg
    all_goals exact prod_nonneg fun i _=>peF_nonneg pp (he.trans_lt (by norm_num)) _ _
  have pinpow : (2:ℝ)^((∑i∈V,pinCount pin i)+(∑i∈W,pinCount pin i)) ≤ 65536 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) q).trans_eq (by norm_num)
  let t := Real.sqrt ((2:ℝ)^m)
  have t0 : 0≤t := Real.sqrt_nonneg _
  have t2 : t^2=(2:ℝ)^m := Real.sq_sqrt (by positivity)
  have rt : √((2:ℝ)^(m+(∑i∈V,pinCount pin i)+(∑i∈W,pinCount pin i))*F) ≤ (2592/10)*t := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by norm_num) t0,?_⟩
    rw [Nat.add_assoc,pow_add,show (2592/10*t)^2=(2592/10)^2*t^2 by ring,t2,mul_assoc]
    rw [mul_comm ((2592/10:ℝ)^2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul pinpow Fbound Fpos (by norm_num)).trans (by norm_num)
  have den : (99999/100000:ℝ)^2≤(1-ePin p 12 M.card 4)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [he]) 2
  have pr : (k:ℝ)*r^2*(2592/10*t)/(1-ePin p 12 M.card 4)^2 ≤ (13/5)*(fee X c:ℝ)*r^2 := by
    rw [div_le_iff₀ (pow_pos (by linarith only [he]) _)]
    have rr := rounded_ge m
    change 100*t≤_ at rr
    have lifted := mul_le_mul_of_nonneg_left rr (show 0≤(k:ℝ)*r^2 by positivity)
    have lower := mul_le_mul_of_nonneg_left den (show 0≤(13/5:ℝ)*((k:ℝ)*(rounded m:ℝ))*r^2 by positivity)
    change _ ≤ 13/5*(((k*rounded m:ℕ):ℝ))*r^2*(1-ePin p 12 M.card 4)^2
    rw [Nat.cast_mul]
    nlinarith only [lower,lifted,mul_nonneg (show 0≤(k:ℝ)*r^2 by positivity) t0]
  apply Coll.formBound_of_normalized μ _ hμ
  intro f g
  have E := pe_class_sum_le hW M pin hs hm 4 hd ep s (signs d) D.1 Fr hFr V W (univ\V) (univ\W) hV hWc
    (fun _ a b=>(mem_sdiff.mp b).2 a) (fun _ a b=>(mem_sdiff.mp b).2 a) (fun e _=>cv e) cf (Nat.cast_nonneg k) hk' f g
  simp only [ZMod.card] at E
  have eq (x y : Flat p) : (∑S∈cls X D.1 D.2,∏e∈S,chiPair (matrix d) e x y)=classKer s D.1 Fr x y :=
    sum_cls_eq_classKer s X D.1 D.2 cls0.1 cls0.2.2 x y
  simp only [eq]
  apply E.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply le_trans _ pr
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left rt (by positivity)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
