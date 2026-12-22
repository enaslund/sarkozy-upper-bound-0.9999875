module

public import Supplement.SelectedUpperRowOrdinaryLayerExtraction

/-! All nonstar masks of the 48 matching or 72 folded arcs and all strict exterior collisions. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.Extraction
  Sarkozy.ExtractionK Sarkozy.JointRows
open OrdinaryLayer.Extraction (count_error monomial)
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem count_ten (hp : cutoff≤p) {z : ℕ} (hz : z≤12) : ePin p 12 z 10 ≤ 1/1000 := by
  let r := (√(p:ℝ))⁻¹
  have hr : 0≤r := by dsimp [r]; positivity
  have hs : r≤1/10^30 := rate hp
  have z' : (z:ℝ)≤12 := by exact_mod_cast hz
  have k := mul_le_mul_of_nonneg_right (show (2*(12:ℝ)+z)≤36 by linarith) (sq_nonneg r)
  have b := pow_le_pow_left₀ hr hs 2
  unfold ePin
  norm_num only [Nat.cast_ofNat]
  change (1024:ℝ)*((24+(z:ℝ))*r^2+5*r) ≤ _
  nlinarith only [k,b,hs]

omit [Fact p.Prime] in
private theorem collision_d (hp : cutoff≤p) {z : ℕ} (hz : z≤12)
    (N : Fin 12 → Finset (Fin 12)) (hN : ∀ i,(N i).card≤6) :
    pinD p z 4 N ≤ 589824*(√(p:ℝ))⁻¹^2 := by
  let r := (√(p:ℝ))⁻¹
  have hr : 0≤r := by positivity
  have hr2 := pow_le_pow_left₀ hr (rate hp) 2
  have u : pinU p 4 N ≤ 147456*r^2 := by
    unfold pinU
    rw [mul_comm (147456:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    calc
      _ ≤ ∑ _j : Fin 12, ∑ _i : Fin 12, (2:ℝ)^10 := sum_le_sum fun j _=>sum_le_sum fun i _=>
        pow_le_pow_right₀ (by norm_num) (by have := hN j; omega)
      _ = _ := by norm_num
  have u0 : 0≤pinU p 4 N := by unfold pinU; positivity
  have u1 : pinU p 4 N≤1 := by linarith only [u,hr2]
  have expU : Real.exp (pinU p 4 N)-1 ≤ 294912*r^2 := by
    have h := SpectralD.exp_remainder_le_square u0 u1
    nlinarith only [h,u,sq_nonneg (pinU p 4 N),mul_nonneg u0 (sub_nonneg.mpr u1)]
  have cap : pinUps p z 4 N ≤ (1001/1000:ℝ)^12 := by
    calc
      _ ≤ ∏ _j : Fin 12,(1001/1000:ℝ) := prod_le_prod₀
        (fun i _=>by unfold ePin; positivity) (fun i _=>by
          have h := ePin_mono (p:ℝ) 12 z (show 4+(N i).card≤10 by have := hN i; omega)
          linarith only [h,count_ten hp hz])
      _ = _ := by simp [div_pow]
  have he := count_error hp hz
  have d0 : 0 < 1-ePin p 12 z 4 := by linarith
  have den := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 99/100)
    (show (99/100:ℝ)≤1-ePin p 12 z 4 by linarith) 12
  have ratio : pinUps p z 4 N/(1-ePin p 12 z 4)^12 ≤ 2 := by
    rw [div_le_iff₀ (pow_pos d0 _)]
    linarith only [cap,den]
  exact (mul_le_mul ratio expU (sub_nonneg.mpr (Real.one_le_exp_iff.mpr u0)) (by norm_num)).trans_eq (by ring)

theorem collision_matrix (s : Bool) (hp : cutoff≤p) (W : WeilBound (ZMod p)) (M : Finset (ZMod p)) (hz : M.card≤12)
    (pin : Fin 12→ZMod p→ℤ) (hs : ∀ i t,pin i t=0 ∨ pin i t=1 ∨ pin i t= -1)
    (hm : ∀ i t,pin i t≠0 → t∈M) (hd : ∀ i,pinCount pin i≤4)
    (μ : FiniteLaw (Fin 12→ZMod p)) (hμ : ∀ x,μ.weight x=if x∈pinLab M pin then ((pinLab M pin).card:ℝ)⁻¹ else 0) :
    FormBound μ (pinKer (matrix s)) (589824*(√(p:ℝ))⁻¹^2) := by
  let D := matrix s
  have pm := signs s
  have he := (count_error hp hz).trans_lt (by norm_num : (1/1000000:ℝ)<1)
  have hop := pinned_collision_opBound W M pin hs hm 4 hd (by simpa only [ZMod.card] using he) D pm
  simp only [ZMod.card] at hop
  apply FormBound.mono (Coll.formBound_of_opBound μ (pinLab M pin) hμ _ (Real.sqrt_nonneg _) hop)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  simpa only [pow_two] using mul_le_mul
    (collision_d hp hz (pinNX D) (by cases s <;> decide +kernel)) (collision_d hp hz (pinNY D) (by cases s <;> decide +kernel))
    (pinD_nonneg p M.card 4 _ he) (by positivity)

theorem nonstar_matrix (s : Bool) (hp : cutoff≤p) (W : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (M : Finset (ZMod p)) (hz : M.card≤12) (pin : Fin 12→ZMod p→ℤ)
    (hs : ∀ i t,pin i t=0 ∨ pin i t=1 ∨ pin i t= -1)
    (hm : ∀ i t,pin i t≠0 → t∈M) (hd : ∀ i,pinCount pin i≤4)
    (μ : FiniteLaw (Fin 12→ZMod p)) (hμ : ∀ x,μ.weight x=if x∈pinLab M pin then ((pinLab M pin).card:ℝ)⁻¹ else 0) :
    FormBound μ (Coll.nsKer (matrix s)) ((600*(2:ℝ)^(if s then 72 else 48 : ℕ))*(√(p:ℝ))⁻¹^2) := by
  let D := matrix s
  have pm := signs s
  have hc : ((nonstars (Coll.pairSet D)).card:ℝ)≤2^(if s then 72 else 48 : ℕ) := by
    exact_mod_cast (calc
      (nonstars (Coll.pairSet D)).card ≤ (Coll.pairSet D).powerset.card := card_filter_le _ _
      _ = 2^(if s then 72 else 48 : ℕ) := by rw [card_powerset, edges s])
  have H := formBound_sum (nonstars (Coll.pairSet D)) (μ:=μ) (K:=fun S x y=>∏ e∈S,chiPair D e x y)
    (e:=fun _=>600*(√(p:ℝ))⁻¹^2) (fun S hS=>Coll.formBound_of_normalized μ _ hμ _
      (monomial hp W h4 M hz pin hs hm hd D pm S (mem_nonstars.mp hS).2
        (fun e he=>(mem_filter.mp ((mem_nonstars.mp hS).1 he)).2)))
  apply FormBound.mono H
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ)≤600*(√(p:ℝ))⁻¹^2)).trans_eq (by cases s <;> norm_num <;> ring)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
