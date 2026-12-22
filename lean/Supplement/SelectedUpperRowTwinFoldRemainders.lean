module

public import Supplement.SelectedUpperRowTwinMarginal

/-! Every nonstar mask of the twenty folded or eight matching arcs and every exterior
collision on the strict six-site law is included. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Fold
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.Extraction
  Sarkozy.ExtractionK Sarkozy.JointRows
open LayerFold.Extraction (count_error monomial)
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem count_six (hp : 10^14≤p) {z : ℕ} (hz : z≤6) : ePin p 6 z 6 ≤ 1/1000 := by
  let r := (√(p:ℝ))⁻¹
  have hr : 0≤r := by dsimp [r]; positivity
  have hs : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have z' : (z:ℝ)≤6 := by exact_mod_cast hz
  have k := mul_le_mul_of_nonneg_right (show (2*(6:ℝ)+z)≤18 by linarith) (sq_nonneg r)
  have b := pow_le_pow_left₀ hr hs 2
  unfold ePin
  norm_num only [Nat.cast_ofNat]
  change (64:ℝ)*((12+(z:ℝ))*r^2+3*r) ≤ _
  nlinarith only [k,b,hs]

omit [Fact p.Prime] in
private theorem collision_d (hp : 10^14≤p) {z : ℕ} (hz : z≤6)
    (N : Fin 6 → Finset (Fin 6)) (hN : ∀ i,(N i).card≤4) :
    pinD p z 2 N ≤ 9216*(√(p:ℝ))⁻¹^2 := by
  let r := (√(p:ℝ))⁻¹
  have hr : 0≤r := by positivity
  have hr2 := pow_le_pow_left₀ hr (RowFoldE.inv_sqrt_le hp) 2
  have u : pinU p 2 N ≤ 2304*r^2 := by
    unfold pinU
    rw [mul_comm (2304:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    calc
      _ ≤ ∑ _j : Fin 6, ∑ _i : Fin 6, (2:ℝ)^6 := sum_le_sum fun j _=>sum_le_sum fun i _=>
        pow_le_pow_right₀ (by norm_num) (by have := hN j; omega)
      _ = _ := by norm_num
  have u0 : 0≤pinU p 2 N := by unfold pinU; positivity
  have u1 : pinU p 2 N≤1 := by linarith only [u,hr2]
  have expU : Real.exp (pinU p 2 N)-1 ≤ 4608*r^2 := by
    have h := SpectralD.exp_remainder_le_square u0 u1
    nlinarith only [h,u,sq_nonneg (pinU p 2 N),mul_nonneg u0 (sub_nonneg.mpr u1)]
  have cap : pinUps p z 2 N ≤ (1001/1000:ℝ)^6 := by
    calc
      _ ≤ ∏ _j : Fin 6,(1001/1000:ℝ) := prod_le_prod₀
        (fun i _=>by unfold ePin; positivity) (fun i _=>by
          have h := ePin_mono (p:ℝ) 6 z (show 2+(N i).card≤6 by have := hN i; omega)
          linarith only [h,count_six hp hz])
      _ = _ := by simp [div_pow]
  have he := count_error hp hz
  have d0 : 0 < 1-ePin p 6 z 2 := by linarith
  have den := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 99/100)
    (show (99/100:ℝ)≤1-ePin p 6 z 2 by linarith) 6
  have ratio : pinUps p z 2 N/(1-ePin p 6 z 2)^6 ≤ 2 := by
    rw [div_le_iff₀ (pow_pos d0 _)]
    linarith only [cap,den]
  exact (mul_le_mul ratio expU (sub_nonneg.mpr (Real.one_le_exp_iff.mpr u0)) (by norm_num)).trans_eq (by ring)

theorem collision_matrix (s : Bool) (hp : 10^14≤p) (W : WeilBound (ZMod p)) (M : Finset (ZMod p)) (hz : M.card≤6)
    (pin : Fin 6→ZMod p→ℤ) (hs : ∀ i t,pin i t=0 ∨ pin i t=1 ∨ pin i t= -1)
    (hm : ∀ i t,pin i t≠0 → t∈M) (hd : ∀ i,pinCount pin i≤2)
    (μ : FiniteLaw (Fin 6→ZMod p)) (hμ : ∀ x,μ.weight x=if x∈pinLab M pin then ((pinLab M pin).card:ℝ)⁻¹ else 0) :
    FormBound μ (pinKer (matrix s)) (9216*(√(p:ℝ))⁻¹^2) := by
  let D := matrix s
  have pm := signs s
  have he := (count_error hp hz).trans_lt (by norm_num : (1/1000000:ℝ)<1)
  have hop := pinned_collision_opBound W M pin hs hm 2 hd (by simpa only [ZMod.card] using he) D pm
  simp only [ZMod.card] at hop
  apply FormBound.mono (Coll.formBound_of_opBound μ (pinLab M pin) hμ _ (Real.sqrt_nonneg _) hop)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  simpa only [pow_two] using mul_le_mul
    (collision_d hp hz (pinNX D) (by cases s <;> decide +kernel)) (collision_d hp hz (pinNY D) (by cases s <;> decide +kernel))
    (pinD_nonneg p M.card 2 _ he) (by positivity)

theorem collision (hp : 10^14≤p) (W : WeilBound (ZMod p)) (M : Finset (ZMod p)) (hz : M.card≤6)
    (pin : Fin 6→ZMod p→ℤ) (hs : ∀ i t,pin i t=0 ∨ pin i t=1 ∨ pin i t= -1)
    (hm : ∀ i t,pin i t≠0 → t∈M) (hd : ∀ i,pinCount pin i≤2)
    (μ : FiniteLaw (Fin 6→ZMod p)) (hμ : ∀ x,μ.weight x=if x∈pinLab M pin then ((pinLab M pin).card:ℝ)⁻¹ else 0) :
    FormBound μ (pinKer sign) (9216*(√(p:ℝ))⁻¹^2) := collision_matrix true hp W M hz pin hs hm hd μ hμ

theorem nonstar_matrix (s : Bool) (hp : 10^14≤p) (W : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (M : Finset (ZMod p)) (hz : M.card≤6) (pin : Fin 6→ZMod p→ℤ)
    (hs : ∀ i t,pin i t=0 ∨ pin i t=1 ∨ pin i t= -1)
    (hm : ∀ i t,pin i t≠0 → t∈M) (hd : ∀ i,pinCount pin i≤2)
    (μ : FiniteLaw (Fin 6→ZMod p)) (hμ : ∀ x,μ.weight x=if x∈pinLab M pin then ((pinLab M pin).card:ℝ)⁻¹ else 0) :
    FormBound μ (Coll.nsKer (matrix s)) ((if s then 34603008 else 8448)*(√(p:ℝ))⁻¹^2) := by
  let D := matrix s
  have pm := signs s
  have hc : ((nonstars (Coll.pairSet D)).card:ℝ)≤2^(if s then 20 else 8 : ℕ) := by
    exact_mod_cast (calc
      (nonstars (Coll.pairSet D)).card ≤ (Coll.pairSet D).powerset.card := card_filter_le _ _
      _ = 2^(if s then 20 else 8 : ℕ) := by rw [card_powerset, show (Coll.pairSet D).card=(if s then 20 else 8 : ℕ) by cases s <;> decide +kernel])
  have H := formBound_sum (nonstars (Coll.pairSet D)) (μ:=μ) (K:=fun S x y=>∏ e∈S,chiPair D e x y)
    (e:=fun _=>33*(√(p:ℝ))⁻¹^2) (fun S hS=>Coll.formBound_of_normalized μ _ hμ _
      (monomial hp W h4 M hz pin hs hm hd D pm S (mem_nonstars.mp hS).2
        (fun e he=>(mem_filter.mp ((mem_nonstars.mp hS).1 he)).2)))
  apply FormBound.mono H
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ)≤33*(√(p:ℝ))⁻¹^2)).trans_eq (by cases s <;> norm_num <;> ring)

theorem nonstar (hp : 10^14≤p) (W : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (M : Finset (ZMod p)) (hz : M.card≤6) (pin : Fin 6→ZMod p→ℤ)
    (hs : ∀ i t,pin i t=0 ∨ pin i t=1 ∨ pin i t= -1)
    (hm : ∀ i t,pin i t≠0 → t∈M) (hd : ∀ i,pinCount pin i≤2)
    (μ : FiniteLaw (Fin 6→ZMod p)) (hμ : ∀ x,μ.weight x=if x∈pinLab M pin then ((pinLab M pin).card:ℝ)⁻¹ else 0) :
    FormBound μ (Coll.nsKer sign) (34603008*(√(p:ℝ))⁻¹^2) := nonstar_matrix true hp W h4 M hz pin hs hm hd μ hμ

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Fold
