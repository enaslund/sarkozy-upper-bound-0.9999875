module

public import Supplement.SelectedOrdinaryColumnExpansion
public import Supplement.SelectedOrdinaryBaseCharacters
public import Sarkozy.JointRows.StarFeaturesAllPrimes
public import Sarkozy.Cuts.NormSums

/-! The complementary coordinate means on the twelve-site product law each gain a second inverse square-root. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
  Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.PartVLaws
variable {p : ℕ} [Fact p.Prime]

theorem abs_sign (d : Bool) (i j : I) : |(matrix d i j:ℝ)|≤1 := by
  rcases signs d i j with h|h|h <;> rw [h] <;> norm_num

theorem abs_signProduct (d : Bool) (T : Finset I) (j : I) : |(signProduct (matrix d) T j:ℝ)|≤1 := by
  simp only [signProduct,Int.cast_prod,Finset.abs_prod]
  calc _ ≤ ∏_i∈T,(1:ℝ) := prod_le_prod₀ (fun _ _=>abs_nonneg _) (fun i _=>abs_sign d i j)
       _ = _ := by simp

theorem comp_bound (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (d : Bool) (T : Finset I) (j : I) (t : ZMod p) (nz : (Base.sites hp W hb j).weight t≠0) :
    |complement (Base.sites hp W hb) (matrix d) T j t-1|≤1104*(√(p:ℝ))⁻¹ := by
  let ν:=Base.sites hp W hb
  let r:=(√(p:ℝ))⁻¹
  let β:=46*r
  have r0 : 0≤r := by positivity
  have h0 : 0≤β := by positivity
  have H := Star.abs_prod_one_add_sub_one_le (univ \ T) (fun i=>(matrix d i j:ℝ)*mchi (ν i) t)
    (β:=β) (fun i _=>by
      rw [abs_mul]
      exact (mul_le_mul (abs_sign d i j) (Base.mean_on_sites hp W hb j i t nz) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _))
  have a:=pow_le_pow_right₀ (by linarith only [h0] : 1≤1+β) (show (univ \ T).card≤12 from (card_le_univ _).trans_eq (by decide))
  have r1 : r≤1/10^7 := Base.rate hp
  have t0:=one_add_pow_le h0 12 (by dsimp only [β];push_cast;linarith only [r1])
  change |(∏i∈univ \ T,(1+(matrix d i j:ℝ)*mchi (ν i) t))-1|≤1104*r
  push_cast at t0
  dsimp only [β] at H a t0
  linarith only [H,a,t0]

theorem piece_norm (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (d : Bool) (T : Finset I) (ne : T.Nonempty) (j : I) :
    let ν:=Base.sites hp W hb
    nrm (blockLaw ν) (wOp ν T (oneTerm ν d T j)) ≤ if T∈(pinNY (matrix d) j).powerset then 18000/(p:ℝ) else 0 := by
  classical
  intro ν
  let μ:=FiniteLaw.uniform (ZMod p)
  let r:=(√(p:ℝ))⁻¹
  let F:=oneTerm ν d T j
  let ρ:=fun t=>(p:ℝ)*(ν j).weight t
  have rr : r^2=(p:ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have r0 : 0≤r := by positivity
  have k0 : 0≤κ := by norm_num [κ,c]
  by_cases inside : T∈(pinNY (matrix d) j).powerset
  · rw [ite_eq_left inside]
    have a0 (t : ZMod p) : 0≤ρ t := mul_nonneg (Nat.cast_nonneg _) ((ν j).nonneg _)
    have a1 (t : ZMod p) : ρ t≤κ := by
      have h:=Base.density hp W hb j t
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Fact.out:p.Prime).pos)] at h
      exact (mul_comm ..).trans_le h
    have mass : μ.expect ρ=1 := by
      have e:=change_measure (ν j) (fun _=>1)
      simpa only [mul_one,FiniteLaw.expect_const] using e
    have point (t : ZMod p) : |F t| ≤ρ t*(1104*r) := by
      by_cases nz : (ν j).weight t=0
      · simp only [F,oneTerm,ρ,nz,mul_zero,zero_mul,abs_zero,le_refl]
      · have a:=comp_bound hp W hb d T j t nz
        change |(signProduct (matrix d) T j:ℝ)*(ρ t)*(complement ν (matrix d) T j t-1)|≤_
        rw [abs_mul,abs_mul,abs_of_nonneg (a0 t)]
        have f:=(mul_le_mul_of_nonneg_right (abs_signProduct d T j) (a0 t)).trans_eq (one_mul _)
        exact mul_le_mul f a (abs_nonneg _) (a0 t)
    have sq (t : ZMod p) : F t*F t ≤ ρ t*(κ*(1104*r)^2) := by
      have z:=pow_le_pow_left₀ (abs_nonneg _) (point t) 2
      rw [sq_abs,mul_pow] at z
      have a:=mul_le_mul_of_nonneg_right (a1 t) (a0 t)
      nlinarith only [z,mul_le_mul_of_nonneg_right a (sq_nonneg (1104*r))]
    have normF : ip μ F F≤κ*(1104*r)^2 := by
      have m:=μ.expect_mono sq
      rw [FiniteLaw.expect_mul_const,mass,one_mul] at m
      exact m
    have odd : p≠2 := by omega
    have h:=wOp_norm_le_odd odd ν T ne (fun i _ t=>Base.density hp W hb i t) F
    rw [←rr] at h
    have sqc:=h.trans (mul_le_mul_of_nonneg_left normF (mul_nonneg k0 (sq_nonneg r)))
    rw [ip_self_eq] at sqc
    apply (sq_le_sq₀ (FiveType.nrm_nonneg ..) (by positivity)).mp
    rw [div_eq_mul_inv,←rr]
    apply sqc.trans
    norm_num only [κ,c]
    nlinarith only [sq_nonneg (r^2)]
  · rw [ite_eq_right inside]
    obtain ⟨i,m,no⟩:=not_subset.mp (fun h=>inside (mem_powerset.mpr h))
    have zero : matrix d i j=0 := by by_contra nz;exact no (mem_filter.mpr ⟨mem_univ _,nz⟩)
    have cf : signProduct (matrix d) T j=0 := prod_eq_zero m zero
    have f : oneTerm ν d T j=fun _=>0 := by funext t;simp only [oneTerm,cf,Int.cast_zero,zero_mul]
    rw [f]
    apply nrm_le_of_abs_le _ _ le_rfl
    intro x _
    simp only [wOp,zero_mul,FiniteLaw.expect_const,abs_zero,le_refl]

theorem correction_norm (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (d : Bool) :
    let ν:=Base.sites hp W hb
    nrm (blockLaw ν) (correction ν d)≤12*(if d then (64:ℝ) else 16)*(18000/(p:ℝ)) := by
  intro ν
  let price:=(18000:ℝ)/(p:ℝ)
  have q0 : 0≤price := by positivity
  have col (j : I) : nrm (blockLaw ν) (fun x=>∑T∈nonempty,wOp ν T (oneTerm ν d T j) x)≤(if d then (64:ℝ) else 16)*price := by
    apply (Cuts.nrm_sum_le (blockLaw ν) nonempty (fun T=>wOp ν T (oneTerm ν d T j))).trans
    apply (sum_le_sum fun T m=>piece_norm hp h3 W hb d T (nonempty_iff_ne_empty.mpr (mem_erase.mp m).1) j).trans
    rw [sum_ite_mem,sum_const,nsmul_eq_mul]
    have m := card_le_card (inter_subset_right (s₁:=nonempty) (s₂:=(pinNY (matrix d) j).powerset))
    rw [card_powerset,degrees] at m
    apply mul_le_mul_of_nonneg_right _ q0
    cases d <;> exact_mod_cast m
  apply (Cuts.nrm_sum_le (blockLaw ν) univ (fun j x=>∑T∈nonempty,wOp ν T (oneTerm ν d T j) x)).trans
  apply (sum_le_sum (fun j _=>col j)).trans_eq
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
