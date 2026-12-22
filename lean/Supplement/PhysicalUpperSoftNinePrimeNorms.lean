module

public import Supplement.PhysicalUpperSoftNinePrimeComparison

/-! Coarse centered prime norms for sectors of the independent block product
involving two or more primes. The old and corrected norms are both of order
one over the square root of the prime with absolute constants 5 and 9. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralC Sarkozy.Labellings Sarkozy.UpperComparison Sarkozy.Extraction
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

private theorem old_marginal_rate {p : ℕ} (hp : 2^47 ≤ p) (k : Fin 3) :
    |marginalPrice p (oldTraceTable k) (oldRestPrice k)| ≤ 5*rp p := by
  let n := oldRestPrice k
  let t := oldTraceTable k
  have h : 0 ≤ t.2.2 ∧ t.2.2+n*radiusMax ≤ 5*normFloor := by fin_cases k <;> decide +kernel
  have hc := (Rat.cast_le (K:=ℝ)).mpr h.2
  push_cast at hc
  have non : 0 ≤ (t.2.2:ℝ) := by exact_mod_cast h.1
  have r0 := (Frame.radius hp).1
  have err : massError p t n ≤ 1/500000 := channel_errors hp k false
  have z : (normFloor:ℝ) ≤ 1-massError p t n := by norm_num [normFloor]; linarith only [err]
  have zp : 0<1-massError p t n := by linarith
  change |marginalError p t n/(1-massError p t n)| ≤ _
  have h0 : 0 ≤ marginalError p t n := add_nonneg (mul_nonneg non r0) (by positivity)
  rw [abs_of_nonneg (div_nonneg h0 zp.le),div_le_iff₀ zp]
  unfold marginalError
  rw [div_eq_mul_inv,←Sarkozy.SpectralD.rp_sq]
  have h' := mul_le_mul_of_nonneg_left (exact_radius hp) (Nat.cast_nonneg (α:=ℝ) n)
  have b : (t.2.2:ℝ)+(n:ℝ)*rp p ≤ 5*(normFloor:ℝ) := by linarith only [h',hc]
  nlinarith only [mul_le_mul_of_nonneg_right b r0,mul_le_mul_of_nonneg_right z r0]

private theorem old_price {p : ℕ} [Fact p.Prime] (hp : 2^47 ≤ p) (k : Fin 3) :
    oldCenteredPrice p k+(marginalPrice p (oldTraceTable k) (oldRestPrice k))^2 ≤ 5*rp p*oldFloor p k := by
  have c := scaled_centered hp k false
  have m := pow_le_pow_left₀ (abs_nonneg _) (old_marginal_rate hp k) 2
  rw [sq_abs] at m
  have r0 := (Frame.radius hp).1
  have r := (Frame.radius hp).2
  have d : (99997/100000:ℝ) ≤ oldFloor p k := (floor_range hp k false).1
  simp only [Bool.false_eq_true,ite_false,leadPrice,cRate,Rat.cast_ofNat] at c
  change oldCenteredPrice p k ≤ (4.002:ℝ)*rp p at c
  nlinarith only [c,m,mul_le_mul_of_nonneg_right d r0,mul_le_mul_of_nonneg_right r r0,r0]

theorem chart_pull (P : FiniteLaw (HalfSpace p k × HalfSpace p k)) (f g : HalfSpace p k → ℝ) :
    chartForm P (pull f) (pull g)=form P f g := by
  simp only [chartForm,pull,Function.comp_apply,Equiv.symm_apply_apply,form,Sarkozy.F7Repair.pairForm_apply]

theorem prime_norms (hp : 2^47 ≤ p) (h3 : p%4=3) (w : Target.Weil) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (φ : Pat (st k)) (hc : upperFate (ordinary (st k) φ)=.changed)
    (P : CorrectedPair (rawPair hn φ w hp) (oldMarginal hn₂) (physicalFixSize hp w hn hn₂ φ))
    (f g : HalfSpace p k → ℝ) (hf : (oldMarginal hn₂).expect f=0) (hg : (oldMarginal hn₂).expect g=0) :
    let m := oldMarginal hn₂
    |form (originalPair hn₂) f g|  ≤  5*rp p*nrm m f*nrm m g ∧ |form P.pair f g|  ≤  9*rp p*nrm m f*nrm m g := by
  intro m
  let μ := halfLaw hn
  let K := rawNorm hn (old k)
  have symmK : (fun y x => K x y)=K := by
    funext y x
    change channelH (old k) x y/_=channelH (old k) y x/_
    rw [old_kernel_swap h3]
  have den (v) : ip μ (pull v) (rowFun μ K)=m.expect v :=
    density_ip hn m _ (old_chart_weight h3 hn hn₂) v
  have cen : MarginalMeanZero μ K (pull f) (pull g) := ⟨(den f).trans hf,by rw [symmK,ip_comm,den,hg]⟩
  have b := ((physical_recentered_prices hp h3 (weilBound_of_target w p (by omega)) h4 hn φ hc).1 (pull f) (pull g) cen).1
  rw [←original_chart hn hn₂ h3,chart_pull] at b
  have nn := mul_nonneg (nrm_nonneg μ (pull f)) (nrm_nonneg μ (pull g))
  have ub := mul_le_mul_of_nonneg_right (old_price hp k) nn
  have tr := mul_le_mul_of_nonneg_left (physical_base_norm_product hp h3 w h4 hn hn₂ φ hc f g)
    (by have r := (Frame.radius hp).1; positivity : 0 ≤ 5*rp p)
  have old : |form (originalPair hn₂) f g| ≤ 5*rp p*nrm m f*nrm m g := by nlinarith only [b,ub,tr]
  refine ⟨old,?_⟩
  let D := fun (x y : HalfSpace p k → ℝ) => form P.pair x y-form (originalPair hn₂) x y
  have sig := prime_comparison hp h3 w h4 hn hn₂ φ hc P f g
  dsimp only at sig
  have loss := (abs_add_le ((D f g+D g f)/2) ((D f g-D g f)/2)).trans (add_le_add sig.1 sig.2)
  rw [show (D f g+D g f)/2+(D f g-D g f)/2=D f g by ring] at loss
  have cap : perSym k.castSucc+perSkew k.castSucc ≤ 4 := by fin_cases k <;> decide +kernel
  have hcap : (perSym k.castSucc:ℝ)+(perSkew k.castSucc:ℝ) ≤ 4 := by exact_mod_cast cap
  have remaining := mul_le_mul_of_nonneg_right hcap ((mul_nonneg (mul_nonneg (Frame.radius hp).1 (nrm_nonneg m f)) (nrm_nonneg m g)))
  have total := (abs_add_le (D f g) (form (originalPair hn₂) f g)).trans (add_le_add loss old)
  dsimp only [D] at total
  rw [sub_add_cancel] at total
  nlinarith only [total,remaining]

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
