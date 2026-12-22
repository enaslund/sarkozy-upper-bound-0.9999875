module

public import Supplement.SelectedMiddleL20PinFeatures
public import Sarkozy.L20Cap.AffineMeans

/-! Second moments of the incidence multipliers in the independent half. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
open Finset Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap Sarkozy.SpectralC.TwoLabel
open PrivatePin (Full fullLaw)

variable {p : ℕ} [Fact p.Prime]

private theorem pair_negative [Nonempty (PairT (ZMod p))] (a : ZMod p→ℝ) :
    pairLaw.expect (fun b : PairT (ZMod p) => a b.val.1*a b.val.2)≤((fieldLaw p).expect a)^2 := by
  rw [pairLaw_expect (fun z : ZMod p×ZMod p => a z.1*a z.2),ZMod.card]
  change ((∑ u,∑ v,a u*a v)-∑ u,a u*a u)/_≤_
  rw [←sum_mul_sum,fieldLaw,FiniteLaw.expect_uniform,ZMod.card]
  have hsum := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=a)
  simp only [card_univ,ZMod.card] at hsum
  have h1 : (1:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).one_lt
  have p0 : 0<(p:ℝ) := by linarith
  have pd : 0<(p:ℝ)*(p-1) := mul_pos p0 (by linarith)
  simp only [←sq]
  rw [div_pow,div_le_div_iff₀ pd (sq_pos_of_pos p0)]
  nlinarith only [mul_le_mul_of_nonneg_left hsum p0.le]

theorem incident_sq [Nonempty (PairT (ZMod p))] (h3 : p%4=3) (i : Fin 4) (t : ZMod p) :
    pairLaw.expect (fun b => CorePin.incident i t b^2)≤4 := by
  let μ := fieldLaw p
  let a (s : ZMod p) := (1+sgn i*chi (s-t))^2
  have hsg : sgn i^2=1 := by fin_cases i <;> norm_num [sgn]
  have hs (s : ZMod p) : a s=1+(2*sgn i)*chi (s-t)+chi (s-t)^2 := by
    dsimp [a]; linear_combination chi (s-t)^2*hsg
  have hc : μ.expect (fun s => chi (s-t)^2)≤1 := μ.expect_le_const (fun s => by
    have h := L20Cap.abs_chi_le_one (s-t); simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2)
  have hmean : μ.expect a≤2 := by rw [μ.expect_congr hs,FiniteLaw.expect_add,FiniteLaw.expect_add,FiniteLaw.expect_const,FiniteLaw.expect_const_mul,CorePin.Stars.chi_mean h3,mul_zero,add_zero]; linarith
  have hab : 0≤μ.expect a := μ.expect_nonneg (fun s => sq_nonneg _)
  have H := pair_negative a
  simp only [CorePin.incident,mul_pow]
  exact H.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hmean) (show 0≤2+μ.expect a by linarith)])

noncomputable def eta (p : ℕ) := 2/(p:ℝ)+11/Real.sqrt p

theorem core_mean [Nonempty (CoreT (ZMod p))] (t : ZMod p) :
    coreLaw.expect (fun C : CoreT (ZMod p) => Kz t C.val)=coreLaw.expect (fun C : CoreT (ZMod p) => Kbar C.val) := by
  let K := fun (C : CoreT (ZMod p)) (z : ZMod p) => Kz z C.val
  have ht (a : ZMod p) (C : CoreT (ZMod p)) (z : ZMod p) :
      K (affCoreEquiv (map_one _) a C) (z+a)=K C z := by
    change Kz (z+a) (affCore 1 a C.val)=Kz z C.val
    simpa only [one_mul] using Kz_affine (map_one (quadraticChar (ZMod p))) a z C.val
  calc
    _ = (fieldLaw p).expect (fun s => coreLaw.expect (fun C => K C s)) := by
      simp only [coreKernel_column_mean_const K ht,FiniteLaw.expect_const]
      exact coreKernel_column_mean_const K ht t
    _ = coreLaw.expect (fun C => (fieldLaw p).expect (K C)) := Cuts.expect_comm _ _ _
    _ = _ := by
      apply FiniteLaw.expect_congr; intro C
      rw [fieldLaw,FiniteLaw.expect_uniform]; rfl

theorem core_square [Nonempty (CoreT (ZMod p))] (h3 : p%4=3) (w : Target.Weil) (t : ZMod p) :
    coreLaw.expect (fun C : CoreT (ZMod p) => Kz t C.val^2)≤16*(1+eta p) := by
  simp_rw [show ∀ C : CoreT (ZMod p),Kz t C.val^2=16*Kz t C.val from fun C => Kz_sq (JointRows.PaleyGauss.chi_neg_one h3) C.property t]
  rw [FiniteLaw.expect_const_mul,core_mean]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h := mean_Kbar_le_eta (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega) (weilBound_of_target w p (by omega))
  rw [FiniteLaw.expect_sub,FiniteLaw.expect_const,ZMod.card] at h; unfold eta; linarith

theorem pair_coord [Nonempty (PairT (ZMod p))] (i : Fin 2) (h : ZMod p→ℝ) :
    pairLaw.expect (fun b : PairT (ZMod p) => h (Completions.ends b i))=(fieldLaw p).expect h := by
  rw [PrivatePin.disintegrate_pair i]
  apply FiniteLaw.expect_congr; intro t
  rw [←FiniteLaw.expect_const (PrivatePin.other t) (h t)]
  exact PrivatePin.other_congr t (fun s hs => congrArg h (PrivatePin.pack_ends i hs).1)

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem F_norm (h3 : p%4=3) (i j : Fin 4) (h : ZMod p→ℝ) :
    nrm (fullLaw p) (recOp (fieldLaw p) (F i j) h)≤2*nrm (fieldLaw p) h := by
  apply nrm_le_of_sq_le _ _ (by norm_num)
  rw [show recOp (fieldLaw p) (F i j) h=(fun x : Full p => CorePin.incident j (x.1.val i) x.2*h (x.1.val i)) from funext (action _ _ _)]
  rw [nrm_sq_expect,nrm_sq_expect,PrivatePin.fullLaw,FiniteLaw.expect_product]
  simp only [mul_pow,FiniteLaw.expect_mul_const]
  apply le_trans (coreLaw.expect_mono (g:=fun C : CoreT (ZMod p) => 4*h (C.val i)^2)
    (fun C => mul_le_mul_of_nonneg_right (incident_sq h3 j (C.val i)) (sq_nonneg _)))
  rw [FiniteLaw.expect_const_mul,PositiveRoots.CoherentFrame.core_coordinate_square h3]; norm_num

theorem G_norm (h3 : p%4=3) (w : Target.Weil) (l : Fin 2) (h : ZMod p→ℝ) :
    nrm (fullLaw p) (recOp (fieldLaw p) (G l) h)≤Real.sqrt (16*(1+eta p))*nrm (fieldLaw p) h := by
  have he : 0≤16*(1+eta p) := by unfold eta; positivity
  apply nrm_le_of_sq_le _ _ (Real.sqrt_nonneg _)
  rw [show recOp (fieldLaw p) (G l) h=(fun x : Full p => Kz (Completions.ends x.2 l) x.1.val*h (Completions.ends x.2 l)) from funext (action _ _ _)]
  rw [nrm_sq_expect,nrm_sq_expect,Real.sq_sqrt he,PrivatePin.fullLaw,FiniteLaw.expect_product,Cuts.expect_comm]
  simp only [mul_pow,FiniteLaw.expect_mul_const]
  apply le_trans (pairLaw.expect_mono (g:=fun b : PairT (ZMod p) => (16*(1+eta p))*h (Completions.ends b l)^2)
    (fun b => mul_le_mul_of_nonneg_right (core_square h3 w (Completions.ends b l)) (sq_nonneg _)))
  rw [FiniteLaw.expect_const_mul,pair_coord l (fun z => h z^2)]

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
