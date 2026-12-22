module

public import Supplement.SelectedMiddleCoherentRowBounds
public import Supplement.SelectedMiddleL20TiltPhysicalLinear

/-! The complete weighted sum of all 39 linear chamber traces. The
constant test uses the sharper rows on the support of the old half-law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.PositiveRoots Sarkozy.SpectralC.TwoLabel Sarkozy.Labellings
open Sarkozy.Recentering Sarkozy.SpectralD CoreFibre PairTransform
open Sarkozy.PartV Sarkozy.PartV.CoherentDictionary Sarkozy.PositiveRoots.CoherentFrame
open Protected.PrivatePin (fullLaw)
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def H (x y : Full p) := coherentScore p dictionary39 (chamberConfiguration (labels x) (labels y))
noncomputable def linearK (x y : Full p) := Ksoft x y*H x y

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem linear_form (μ : FiniteLaw (Full p)) (f g : Full p→ℝ) :
    kernelForm μ μ linearK f g=dictionaryEval dictionary39 (fun S => kernelForm μ μ (traceK S) f g) := by
  have he : (linearK (p:=p))=fun x y => (dictionary39.map fun sc => (sc.2:ℝ)*traceK sc.1 x y).sum := by
    funext x y
    change Ksoft x y*(Real.sqrt p*(dictionary39.map fun sc => (sc.2:ℝ)*chamberTrace sc.1 x y).sum)=_
    rw [←mul_assoc,←List.sum_map_mul_left]
    apply congrArg List.sum; apply List.map_congr_left; intro sc _
    unfold traceK; ring
  rw [he,kernelForm_list,dictionaryEval]
  simp_rw [kernelForm_smul]

noncomputable def rowUnits (S : Support) : ℝ := if pureCore S then 8 else 1

theorem units_sum : (dictionary39.map (fun sc => |(sc.2:ℝ)| * rowUnits sc.1)).sum=130/15 := by
  have h := congrArg (fun x : ℚ => (x:ℝ)) cost_total
  simpa only [rowUnits,Rat.cast_list_sum,List.map_map,Function.comp_def,Rat.cast_abs,
    Rat.cast_mul,apply_ite ((↑) : ℚ→ℝ),Rat.cast_ofNat,Rat.cast_one,Rat.cast_div] using h

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem sum_bound (μ : FiniteLaw (Full p)) (f g : Full p→ℝ) (c : Support→ℝ) {a : ℝ}
    (h : ∀ sc∈dictionary39, |kernelForm μ μ (traceK sc.1) f g| ≤ c sc.1*a) :
    |kernelForm μ μ linearK f g| ≤ (dictionary39.map (fun sc => |(sc.2:ℝ)| * c sc.1)).sum*a := by
  rw [linear_form,←List.sum_map_mul_right]
  apply (abs_dictionaryEval_le ..).trans
  apply List.sum_le_sum; intro sc hs
  apply (mul_le_mul_of_nonneg_left (h sc hs) (abs_nonneg _)).trans_eq
  ring

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem clip_nrm (μ : FiniteLaw (Full p)) (f : Full p→ℝ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ x,Avoid x→ |f x| ≤ c) :
    nrm μ (fun x => if Avoid x then f x else 0) ≤ c := by
  apply (abs_le_of_sq_le_sq' _ hc).2
  rw [nrm_sq_expect]
  apply μ.expect_le_const; intro x
  by_cases hx : Avoid x
  · simp only [ite_eq_left hx]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2
  · simpa only [ite_eq_right hx,zero_pow (by decide : 2≠0)] using sq_nonneg c

theorem supported_one (hp : 2^45 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (f : Full p→ℝ) (hf : ∀ x,¬Avoid x→f x=0) :
    |kernelForm (fullLaw p) (fullLaw p) linearK f (fun _ => 1)| ≤ (9*rad p)*nrm (fullLaw p) f := by
  let μ := fullLaw p
  have r0 : 0 ≤ rad p := (rad_pos (p:=p)).le
  have bound (sc : Support×ℚ) (hs : sc∈dictionary39) :
      |kernelForm μ μ (traceK sc.1) f (fun _ => 1)| ≤ rowUnits sc.1*(rad p*nrm μ f) := by
    rw [kernelForm_apply]
    change |ip μ f (traceRow sc.1)| ≤ _
    by_cases hc : pureCore sc.1=true
    · have b := (abs_ip_le μ f _).trans (mul_le_mul_of_nonneg_left (pure_row hp h3 w sc hs hc) (nrm_nonneg μ f))
      simp only [rowUnits,hc,ite_true]
      exact b.trans_eq (by ring)
    · have e : ip μ f (traceRow sc.1)=ip μ f (fun x => if Avoid x then traceRow sc.1 x else 0) := by
        apply μ.expect_congr; intro x; by_cases hx : Avoid x <;> simp [hx,hf]
      have b := clip_nrm μ (traceRow sc.1) r0 (mixed_row hp h3 w sc hs (Bool.eq_false_iff.mpr hc))
      rw [e,rowUnits,ite_eq_right hc]
      exact ((abs_ip_le ..).trans (mul_le_mul_of_nonneg_left b (nrm_nonneg μ f))).trans_eq (by ring)
  have M := sum_bound μ f (fun _ => 1) rowUnits bound
  rw [units_sum] at M
  exact M.trans (by nlinarith only [mul_nonneg r0 (nrm_nonneg μ f)])

theorem independent_full (hp : 2^45 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) linearK f g| ≤ (12000*rad p)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let μ := fullLaw p
  let r := rad p
  have r0 : 0<r := rad_pos
  have R0 := rectangleMassUpper_nonneg (p:=p)
  have R1 := rectangleMassUpper_small_40 (by omega : 2^40 ≤ p)
  have C0 : 0 ≤ coreCubeDensity p/16 := div_nonneg (coreCubeDensity_pos (by omega : 7<p)).le (by norm_num)
  have C1 := core_density_small_40 (by omega : 2^40 ≤ p)
  have fieldFactor (S : Finset (Fin 4)) : coreStarFactor S ≤ 4 := by unfold coreStarFactor; split <;> norm_num
  have n : 0 ≤ nrm μ f*nrm μ g := mul_nonneg (nrm_nonneg ..) (nrm_nonneg ..)
  have single (sc : Support×ℚ) (hs : sc∈dictionary39) :
      |kernelForm μ μ (traceK sc.1) f g| ≤ (4200:ℝ)*(r*nrm μ f*nrm μ g) := by
    let C := coreCubeDensity p/16
    let L := coreStarFactor (coreSupport true sc.1)
    let T := coreStarFactor (coreSupport false sc.1)
    have H := core_diagonal_rectangle h3 (by omega) Rk (mul_nonneg (by norm_num : (0:ℝ) ≤ 256) R0)
      (rectangle_square_rows w h3).1 sc.1 (classes sc hs).1 (classes sc hs).2.1 f g
    have he : traceK sc.1=fun (x y : Full p) => Real.sqrt p*(Rk x.1 y.2*Rk y.1 x.2*chamberTrace sc.1 x y) := by
      funext x y; unfold traceK Ksoft; ring
    rw [he,kernelForm_smul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg _)).trans
    have cost := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left R1 (by norm_num : (0:ℝ) ≤ 256)) C1 C0 (by norm_num))
      (mul_le_mul (fieldFactor (coreSupport true sc.1)) (fieldFactor (coreSupport false sc.1)) (coreStarFactor_nonneg _) (by norm_num))
      (mul_nonneg (coreStarFactor_nonneg _) (coreStarFactor_nonneg _)) (by norm_num)
    change (256*rectangleMassUpper p*C)*(L*T) ≤ _ at cost
    rw [rad_sq]
    calc _ = (Real.sqrt p*rad p)*((256*rectangleMassUpper p*C)*(L*T))*(r*(nrm μ f*nrm μ g)) := by dsimp only [L,T,C,r,μ,fullLaw]; ring
         _ ≤ _ := by rw [rad_sqrt,one_mul]; nlinarith only [mul_le_mul_of_nonneg_right cost (mul_nonneg r0.le n),mul_nonneg r0.le n]
  have M := sum_bound μ f g (fun _ => 4200) single
  have unit : (dictionary39.map fun sc => |(sc.2:ℝ)|).sum=13/5 := by
    have z := congrArg (fun q : ℚ => (q:ℝ)) dictionary39_abs_sum
    simpa only [Rat.cast_list_sum,List.map_map,Function.comp_def,Rat.cast_abs,Rat.cast_ofNat,Rat.cast_div] using z
  rw [List.sum_map_mul_right,unit] at M
  exact M.trans (by nlinarith only [mul_nonneg r0.le n])

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
