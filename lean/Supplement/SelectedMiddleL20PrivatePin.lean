module

public import Sarkozy.L20Cap.CoreCount
public import Sarkozy.L20Cap.Mass
public import Sarkozy.Cuts.ConstantGram
public import Sarkozy.Cuts.Restriction

/-! The private-pin rectangle in Section 20b. Integrating over the four
independent core labels gives its exact Gram, including the constant
input sector. Restriction to admissible cores and exclusion of the pinned
private label are treated with the physical densities. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.PrivatePin
open Finset Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralC.TwoLabel

variable {p : ℕ} [Fact p.Prime]

private noncomputable def factor (i : Fin 4) (z x : ZMod p) := 1+sgn i*chi (z-x)

private theorem first (hm : quadraticChar (ZMod p) (-1)= -1) (hF : ringChar (ZMod p)≠2) (z : ZMod p) :
    (fieldLaw p).expect (fun x => chi (z-x))=0 := by
  change (FiniteLaw.uniform (ZMod p)).expect _=_
  rw [FiniteLaw.expect_uniform]
  simp_rw [chi_sub_comm hm z]
  rw [sum_neg_distrib,L20Cap.sum_chi_shift hF,neg_zero,zero_div]

private theorem second (hm : quadraticChar (ZMod p) (-1)= -1) (hF : ringChar (ZMod p)≠2) (z w : ZMod p) :
    (fieldLaw p).expect (fun x => chi (z-x)*chi (w-x))=
      if z=w then 1-(p:ℝ)⁻¹ else -(p:ℝ)⁻¹ := by
  change (FiniteLaw.uniform (ZMod p)).expect _=_
  rw [FiniteLaw.expect_uniform]
  simp_rw [chi_sub_comm hm z,chi_sub_comm hm w,neg_mul_neg]
  rw [sum_chi_mul_chi hF,ZMod.card]
  have hp : (p:ℝ)≠0 := by exact_mod_cast (Fact.out (p:=p.Prime)).ne_zero
  split_ifs <;> field_simp

private theorem one (hm : quadraticChar (ZMod p) (-1)= -1) (hF : ringChar (ZMod p)≠2) (i : Fin 4) (z : ZMod p) :
    (fieldLaw p).expect (factor i z)=1 := by
  unfold factor
  rw [FiniteLaw.expect_add,FiniteLaw.expect_const,FiniteLaw.expect_const_mul,first hm hF]
  ring

private theorem two (hm : quadraticChar (ZMod p) (-1)= -1) (hF : ringChar (ZMod p)≠2)
    (i : Fin 4) (z w : ZMod p) :
    (fieldLaw p).expect (fun x => factor i z x*factor i w x)=
      if z=w then 2-(p:ℝ)⁻¹ else 1-(p:ℝ)⁻¹ := by
  have hsgn : sgn i*sgn i=1 := by fin_cases i <;> norm_num [sgn]
  have hx (x : ZMod p) : factor i z x*factor i w x=
      (1+sgn i*chi (z-x))+sgn i*chi (w-x)+chi (z-x)*chi (w-x) := by
    unfold factor
    linear_combination chi (z-x)*chi (w-x)*hsgn
  rw [FiniteLaw.expect_congr _ hx]
  simp only [FiniteLaw.expect_add,FiniteLaw.expect_const,FiniteLaw.expect_const_mul,
    first hm hF,second hm hF,mul_zero,add_zero]
  split_ifs <;> ring

/-- The private-pin residual kernel after subtracting its constant kernel. -/
noncomputable def kernel (C : Fin 4→ZMod p) (z : ZMod p) := Kz z C-1

/-- Exact Gram on the independent four-label cube for every auxiliary pair,
including the diagonal. -/
theorem gram (hm : quadraticChar (ZMod p) (-1)= -1) (hF : ringChar (ZMod p)≠2) (z w : ZMod p) :
    gramKer (cube p (Fin 4)) kernel kernel z w=
      (if z=w then (2-(p:ℝ)⁻¹)^4 else (1-(p:ℝ)⁻¹)^4)-1 := by
  have h1 (t : ZMod p) : (cube p (Fin 4)).expect (Kz t)=1 := by
    change (Sarkozy.FiveType.Blocks.blockLaw (fun _ : Fin 4 => fieldLaw p)).expect
      (fun C => ∏ i, factor i t (C i))=_
    rw [Sarkozy.FiveType.Blocks.expect_blockLaw_prod]
    simp only [one hm hF,prod_const_one]
  have h2 : (cube p (Fin 4)).expect (fun C => Kz z C*Kz w C)=
      if z=w then (2-(p:ℝ)⁻¹)^4 else (1-(p:ℝ)⁻¹)^4 := by
    unfold Kz
    simp_rw [←prod_mul_distrib]
    change (Sarkozy.FiveType.Blocks.blockLaw (fun _ : Fin 4 => fieldLaw p)).expect
      (fun C => ∏ i, factor i z (C i)*factor i w (C i))=_
    rw [Sarkozy.FiveType.Blocks.expect_blockLaw_prod _ (fun i x => factor i z x*factor i w x)]
    simp only [two hm hF,prod_const,card_univ,Fintype.card_fin]
    split_ifs <;> rfl
  unfold gramKer
  have hx (C : Fin 4→ZMod p) : kernel C z*kernel C w=Kz z C*Kz w C-Kz z C-Kz w C+1 := by unfold kernel; ring
  rw [FiniteLaw.expect_congr _ hx,FiniteLaw.expect_add,FiniteLaw.expect_sub,FiniteLaw.expect_sub,
    FiniteLaw.expect_const,h1,h1,h2]
  ring

/-- The full cube residual operator costs at most √(15/p), on arbitrary
input functions including those with nonzero mean. -/
theorem cube_energy (hm : quadraticChar (ZMod p) (-1)= -1) (hF : ringChar (ZMod p)≠2) (f : ZMod p→ℝ) :
    nrm (cube p (Fin 4)) (recOp (fieldLaw p) kernel f)^2≤ 15/(p:ℝ)*nrm (fieldLaw p) f^2 := by
  let μ := fieldLaw p
  let q : ℝ := (p:ℝ)⁻¹
  let A : ℝ := (2-q)^4-(1-q)^4
  let e : ℝ := (1-q)^4-1
  have p1 : (1:ℝ)≤p := by exact_mod_cast (show 1≤p from (Fact.out (p:=p.Prime)).pos)
  have qp : 0≤q := inv_nonneg.mpr (by linarith)
  have q1 : q≤1 := by unfold q; rw [inv_le_one₀ (by linarith)]; exact p1
  have ep : e≤0 := by
    unfold e
    exact sub_nonpos.mpr (pow_le_one₀ (by linarith) (by linarith))
  have a15 : A≤15 := by
    unfold A
    nlinarith only [qp,mul_nonneg qp (sub_nonneg.mpr q1),pow_nonneg qp 3]
  have form (z : ZMod p) : recOp μ (gramKer (cube p (Fin 4)) kernel kernel) f z =
      e*μ.expect f + A/(p:ℝ)*f z := by
    have hx (w : ZMod p) : gramKer (cube p (Fin 4)) kernel kernel z w*f w =
        e*f w + (if z=w then A*f w else 0) := by
      rw [gram hm hF]
      by_cases h : z=w <;> simp only [h,↓reduceIte,A,e,q] <;> ring
    unfold recOp
    rw [FiniteLaw.expect_congr _ hx,FiniteLaw.expect_add,FiniteLaw.expect_const_mul]
    change _+(FiniteLaw.uniform (ZMod p)).expect (fun w => if z=w then A*f w else 0)=_
    rw [uniform_diagonal_expect z (fun w => A*f w),ZMod.card]
    ring
  rw [nrm_sq_eq,ip_recOp_recOp]
  change ip μ f (recOp μ (gramKer (cube p (Fin 4)) kernel kernel) f) ≤ _
  rw [funext form,ip_comm,ip_add_left,ip_smul_left μ (A/(p:ℝ)) f f,←nrm_sq_eq]
  have hconst : ip μ (fun _ => e*μ.expect f) f=e*(μ.expect f)^2 := by
    unfold ip
    rw [FiniteLaw.expect_const_mul]; ring
  rw [hconst]
  have hscale := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right a15 (by linarith : (0:ℝ)≤p)) (sq_nonneg (nrm μ f))
  exact (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg ep (sq_nonneg _))).trans hscale

theorem other_mass (t : ZMod p) : L20Cap.prob (fieldLaw p) (fun z => z≠t)=1-(p:ℝ)⁻¹ := by
  unfold L20Cap.prob
  have hx (z : ZMod p) : (if z≠t then (1:ℝ) else 0)=1-(if t=z then 1 else 0) := by
    by_cases h : z=t <;> simp [h,Ne.symm]
  rw [FiniteLaw.expect_congr _ hx,FiniteLaw.expect_sub,FiniteLaw.expect_const]
  change 1-(FiniteLaw.uniform (ZMod p)).expect (fun z => if t=z then 1 else 0)=_
  rw [uniform_diagonal_const,ZMod.card,one_div]

theorem other_pos (t : ZMod p) : 0<L20Cap.prob (fieldLaw p) (fun z => z≠t) := by
  rw [other_mass]
  have h : (1:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).one_lt
  exact sub_pos.mpr ((inv_lt_one₀ (by linarith)).mpr h)

/-- The law of the other private coordinate conditional on the pinned one
being t in the uniform ordered distinct pair. -/
noncomputable def other (t : ZMod p) := L20Cap.condLaw (fieldLaw p) (fun z => z≠t) (other_pos t)

/-- The private-pin estimate δ_b²=240/[p θ(1−1/p)] of the paper, with the
four-label admissible core law and the remaining private coordinate forced
away from the pinned label. -/
theorem physical [Nonempty (CoreT (ZMod p))] (h3 : p%4=3) (h7 : 7<p) (t : ZMod p) (f : ZMod p→ℝ) :
    nrm coreLaw (fun C : CoreT (ZMod p) => recOp (other t) kernel f C.val)^2 ≤
      coreCubeDensity p*(15/(p:ℝ))/(1-(p:ℝ)⁻¹)*nrm (other t) f^2 := by
  let μ := fieldLaw p
  let m := L20Cap.prob μ (fun z => z≠t)
  let g := fun z => (if z≠t then (1:ℝ) else 0)*f z
  have hm : 0 < m := other_pos t
  have hs (C : Fin 4→ZMod p) : recOp (other t) kernel f C=m⁻¹*recOp μ kernel g C := by
    unfold other recOp
    rw [L20Cap.condLaw_expect]
    congr 1
    apply FiniteLaw.expect_congr
    intro z; change _=kernel C z*((if z≠t then (1:ℝ) else 0)*f z); ring
  have hg : nrm μ g^2=m*nrm (other t) f^2 := L20Cap.nrm_condLaw _ _ hm _
  have hcube := cube_energy (JointRows.PaleyGauss.chi_neg_one h3) (by rw [ZMod.ringChar_zmod_n]; omega) g
  change nrm (cube p (Fin 4)) (recOp μ kernel g)^2≤ 15/(p:ℝ)*nrm μ g^2 at hcube
  rw [nrm_sq_expect,hg] at hcube
  have hc := coreLaw_cube_comparison h3 h7 (fun C => (recOp μ kernel g C)^2) (fun _ => sq_nonneg _)
  rw [nrm_sq_expect]
  simp_rw [hs,mul_pow]
  rw [FiniteLaw.expect_const_mul]
  apply (mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hcube (coreCubeDensity_pos h7).le)) (sq_nonneg (m⁻¹))).trans_eq
  rw [←other_mass t]
  change _=coreCubeDensity p*(15/(p:ℝ))/m*nrm (other t) f^2
  field_simp

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.PrivatePin
