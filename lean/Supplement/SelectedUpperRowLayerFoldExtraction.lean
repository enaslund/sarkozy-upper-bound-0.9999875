module

public import Supplement.SelectedUpperRowLayerFoldGeometry
public import Sarkozy.JointRows.PinnedNonstarBound

/-! Six free labels with at most two signed pins each. An extracted
two-by-two rectangle costs at most 33/p on the strict pinned law. This
retains every nonstar of the eighteen physical cross edges. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Extraction

open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.Extraction
  Sarkozy.ExtractionK Sarkozy.JointRows

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem count_error (hp : 10^14≤p) {z : ℕ} (hz : z≤6) : ePin p 6 z 2 ≤ 1/1000000 := by
  let r := (√(p:ℝ))⁻¹
  have hr : 0≤r := by dsimp [r]; positivity
  have hs : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have z' : (z:ℝ)≤6 := by exact_mod_cast hz
  have k := mul_le_mul_of_nonneg_right (show (2*(6:ℝ)+z)≤18 by linarith) (sq_nonneg r)
  have b := pow_le_pow_left₀ hr hs 2
  unfold ePin
  norm_num only [Nat.cast_ofNat, Nat.reducePow, Nat.cast_zero, Nat.cast_one,one_mul]
  change 4*((12+(z:ℝ))*r^2+r) ≤ _
  nlinarith only [k,b,hs]

omit [Fact p.Prime] in
private theorem factor (hp : 10^14≤p) {z d : ℕ} (hz : z≤6) (hd : d≤2) :
    peF p 6 z 2 d 0 ≤ 100001/100000 := by
  have he := count_error hp hz
  have e := ePin_mono (p:ℝ) 6 z hd
  have h := peF_le (show 0<(p:ℝ) by exact_mod_cast (by omega : 0<p)) (he.trans_lt (by norm_num)) d 0
  simp only [add_zero] at h
  apply h.trans
  rw [div_le_iff₀ (by linarith : (0:ℝ)<1-ePin p 6 z 2)]
  have b := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(√(p:ℝ))⁻¹) (RowFoldE.inv_sqrt_le hp) 2
  have cap := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hd)
    (show (0:ℝ)≤(√(p:ℝ))⁻¹^2*6 by positivity)
  push_cast
  nlinarith only [b,cap,he,e]

private theorem empty_factor (hp : 10^14≤p) {z : ℕ} (hz : z≤6)
    (pin : Fin 6→ZMod p→ℤ) (hc : ∀ i,pinCount pin i≤2) (V W : Finset (Fin 6)) :
    peFactor p 6 z 2 pin ∅ V W (univ \ V) (univ \ W) ≤ (100001/100000)^12 := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have he : ePin p 6 z 2<1 := (count_error hp hz).trans_lt (by norm_num)
  have product (C : Finset (Fin 6)) : ∏ i∈C,peF p 6 z 2 (pinCount pin i) 0 ≤ (100001/100000:ℝ)^6 := by
    calc
      _ ≤ ∏ _i∈C,(100001/100000:ℝ) :=
        prod_le_prod₀ (fun i _=>peF_nonneg hp0 he _ _) (fun i _=>factor hp hz (hc i))
      _ = (100001/100000:ℝ)^C.card := prod_const ..
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) ((card_le_univ C).trans_eq (by decide))
  have whole (C : Finset (Fin 6)) : C ∪ (univ \ C) = univ := by ext; simp
  simp only [peFactor,whole,sdiff_self,intH,peColH,notMem_empty,Finset.filter_false,card_empty,
    bot_eq_empty,prod_empty,one_mul,mul_one]
  have h := mul_le_mul (product (univ \ W)) (product (univ \ V))
    (prod_nonneg fun i _=>peF_nonneg hp0 he _ 0) (by positivity)
  exact h.trans_eq (by ring)

theorem monomial (hp : 10^14≤p) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (M : Finset (ZMod p)) (hz : M.card≤6) (pin : Fin 6→ZMod p→ℤ)
    (hpin : ∀ j t,pin j t=0 ∨ pin j t=1 ∨ pin j t= -1)
    (hpinM : ∀ j t,pin j t≠0 → t∈M) (hcount : ∀ j,pinCount pin j≤2)
    (ς : Fin 6→Fin 6→ℤ) (hς : ∀ i j,ς i j=0 ∨ ς i j=1 ∨ ς i j= -1)
    (S : Finset (Fin 6×Fin 6)) (hS : IsNonstar S) (hsign : ∀ e∈S,ς e.1 e.2≠0)
    (f g : (Fin 6→ZMod p)→ℝ) :
    |(∑ x∈pinLab M pin, ∑ y∈pinLab M pin,f x*(∏ e∈S,chiPair ς e x y)*g y)/((pinLab M pin).card:ℝ)^2| ≤
      33*(√(p:ℝ))⁻¹^2 * √((∑ x∈pinLab M pin,f x^2)/(pinLab M pin).card) *
        √((∑ x∈pinLab M pin,g x^2)/(pinLab M pin).card) := by
  obtain ⟨w,hw⟩ := singleton_witness hS
  let V := witV w
  let W := witW w
  have hV : V.card=2 := witness_card_fst hw
  have hWc : W.card=2 := witness_card_snd hw
  have he := count_error hp hz
  have he' : ePin (Fintype.card (ZMod p)) 6 M.card 2 < 1 := by rw [ZMod.card]; exact he.trans_lt (by norm_num)
  have hk := IsWitness.rectKer_opBound_twoCycles hw (by omega : p≠2) h4 ς
    (sign_pm_of_ne_zero hς hsign) (cmp_component_card_le_two (witnessIdx S w))
  have hk' : Influence.OpBound (injTuples (ZMod p) V) (injTuples (ZMod p) W) (rectKer ς S V W)
      (2^twoCycleCount (witnessIdx S w)*√(Fintype.card (ZMod p):ℝ)^2) := by simpa [V,W,witV,witW] using hk
  have cover (e : Fin 6×Fin 6) : (e.1∈V ∧ e.2∈W) ∨ e.1∈univ \ V ∨ e.2∈univ \ W := by
    by_cases x : e.1∈V <;> by_cases y : e.2∈W <;> simp [x,y]
  have h := pe_class_sum_le hW M pin hpin hpinM 2 hcount he' ς hς S ∅
    (fun e h=>False.elim (notMem_empty e h)) V W (univ \ V) (univ \ W) hV hWc
    (fun _ a b=>(mem_sdiff.mp b).2 a) (fun _ a b=>(mem_sdiff.mp b).2 a) (fun e _=>cover e)
    (fun e h=>False.elim (notMem_empty e h)) (by positivity) hk' f g
  simp only [classKer,prod_empty,mul_one,filter_empty,card_empty,zero_add,ZMod.card] at h
  have weight (C : Finset (Fin 6)) (hC : C.card=2) : ∑ i∈C,pinCount pin i ≤ 4 := by
    calc
      _ ≤ ∑ _i∈C,2 := sum_le_sum fun i _=>hcount i
      _ = 4 := by simp [hC]
  have expn : (∑ i∈V,pinCount pin i)+(∑ i∈W,pinCount pin i)≤8 := Nat.add_le_add (weight V hV) (weight W hWc)
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hf0 : 0≤peFactor p 6 M.card 2 pin ∅ V W (univ \ V) (univ \ W) := by
    unfold peFactor
    repeat' apply mul_nonneg
    all_goals exact prod_nonneg fun i _=>peF_nonneg hp0 (he.trans_lt (by norm_num)) _ _
  have sq : √(2^((∑ i∈V,pinCount pin i)+(∑ i∈W,pinCount pin i)) * peFactor p 6 M.card 2 pin ∅ V W (univ \ V) (univ \ W)) ≤ (1601:ℝ)/100 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    exact (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) expn)
      (empty_factor hp hz pin hcount V W) hf0 (by positivity)).trans (by norm_num)
  have hk1 : (2:ℝ)^twoCycleCount (witnessIdx S w) ≤ 2 := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (cmp_twoCycleCount_le_one (witnessIdx S w))
  have den : (99/100:ℝ) ≤ (1-ePin p 6 M.card 2)^2 := by nlinarith [sq_nonneg (ePin p 6 M.card 2)]
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [div_le_iff₀ (pow_pos (by linarith : (0:ℝ)<1-ePin p 6 M.card 2) 2)]
  have k := mul_le_mul (mul_le_mul_of_nonneg_right hk1 (sq_nonneg _)) sq (Real.sqrt_nonneg _) (by positivity)
  have j := mul_le_mul_of_nonneg_left den (show 0≤33*(√(p:ℝ))⁻¹^2 by positivity)
  nlinarith only [k,j,sq_nonneg ((√(p:ℝ))⁻¹)]

theorem nonstar (hp : 10^14≤p) (W : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (M : Finset (ZMod p)) (hz : M.card≤6) (pin : Fin 6→ZMod p→ℤ)
    (hs : ∀ i t,pin i t=0 ∨ pin i t=1 ∨ pin i t= -1)
    (hm : ∀ i t,pin i t≠0 → t∈M) (hd : ∀ i,pinCount pin i≤2)
    (μ : FiniteLaw (Fin 6→ZMod p)) (hμ : ∀ x,μ.weight x=if x∈pinLab M pin then ((pinLab M pin).card:ℝ)⁻¹ else 0) :
    FormBound μ (Coll.nsKer sign) (8650752*(√(p:ℝ))⁻¹^2) := by
  have pm : ∀ i j,sign i j=0 ∨ sign i j=1 ∨ sign i j= -1 := by decide +kernel
  have hc : ((nonstars (Coll.pairSet sign)).card:ℝ)≤2^18 := by
    exact_mod_cast (calc
      (nonstars (Coll.pairSet sign)).card ≤ (Coll.pairSet sign).powerset.card := card_filter_le _ _
      _ = 2^18 := by rw [card_powerset, show (Coll.pairSet sign).card=18 by decide +kernel])
  have H := formBound_sum (nonstars (Coll.pairSet sign)) (μ:=μ) (K:=fun S x y=>∏ e∈S,chiPair sign e x y)
    (e:=fun _=>33*(√(p:ℝ))⁻¹^2) (fun S hS=>Coll.formBound_of_normalized μ _ hμ _
      (monomial hp W h4 M hz pin hs hm hd sign pm S (mem_nonstars.mp hS).2
        (fun e he=>(mem_filter.mp ((mem_nonstars.mp hS).1 he)).2)))
  apply FormBound.mono H
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ)≤33*(√(p:ℝ))⁻¹^2)).trans_eq (by ring)

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Extraction
