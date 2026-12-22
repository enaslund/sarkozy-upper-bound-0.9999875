module

public import Supplement.SelectedMiddleL10Triangles
public import Sarkozy.L20Cap.AffineGram

/-! The exact second singular value of point versus directed edge in one cyclic
Paley triangle. The two-point Gram is constant off the diagonal by symmetry and
square-affine invariance. -/

@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRoot.L10.Incidence
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.Cuts Sarkozy.Recentering

variable {p : ℕ} [Fact p.Prime]
abbrev Arc (p : ℕ) [Fact p.Prime] := {e : ZMod p × ZMod p // quadraticChar (ZMod p) (e.2-e.1) = 1}

instance : Nonempty (Arc p) := ⟨⟨(0,1),by change quadraticChar _ (1-0) = 1; exact (congrArg (quadraticChar (ZMod p)) (show (1:ZMod p)-0=1 by ring)).trans (map_one _)⟩⟩

noncomputable def arcLaw (p : ℕ) [Fact p.Prime] := FiniteLaw.uniform (Arc p)

def incident (e : Arc p) (a : ZMod p) : Prop :=
  quadraticChar (ZMod p) (a-e.val.2) = 1 ∧ quadraticChar (ZMod p) (e.val.1-a) = 1

instance (e : Arc p) (a : ZMod p) : Decidable (incident e a) := by unfold incident; infer_instance

noncomputable def K (e : Arc p) (a : ZMod p) : ℝ := if incident e a then 4*(p:ℝ)/(p+1) else 0

theorem row_card (h3 : p%4=3) (e : Arc p) :
    4 * ((univ.filter (incident e)).card:ℝ) = (p:ℝ)+1 := by
  have en : e.val.1 ≠ e.val.2 := by
    intro h
    have hh := e.property
    rw [h,sub_self,quadraticChar_zero] at hh
    norm_num at hh
  have he := (TraceMixing.paley_tournament (by rwa [ZMod.card] : Fintype.card (ZMod p)%4=3) en).mp e.property
  have h := TraceMixing.card_path (by rw [ZMod.ringChar_zmod_n]; omega : ringChar (ZMod p) ≠ 2)
    (by rwa [ZMod.card]) en.symm
  rw [ite_eq_right he,mul_zero,sub_zero,ZMod.card] at h
  exact_mod_cast h

private theorem row_uniform {e : Arc p} (h3 : p%4=3) :
    (FiniteLaw.uniform (ZMod p)).expect (fun a => if incident e a then (1:ℝ) else 0) = (p+1)/(4*(p:ℝ)) := by
  have hh := row_card h3 e
  rw [FiniteLaw.expect_uniform,ZMod.card]
  simp only [sum_boole]
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp [hp]
  linarith

theorem row_normalized (h3 : p%4=3) (e : Arc p) : (FiniteLaw.uniform (ZMod p)).expect (K e) = 1 := by
  have hh (a : ZMod p) : K e a = (4*(p:ℝ)/(p+1))*(if incident e a then 1 else 0) := by
    unfold K
    split_ifs <;> ring
  rw [show K e = _ from funext hh,FiniteLaw.expect_const_mul,row_uniform h3]
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp

private theorem row_centered (h3 : p%4=3) (e : Arc p) :
    (FiniteLaw.uniform (ZMod p)).expect (fun a => K e a - 1) = 0 := by
  rw [FiniteLaw.expect_sub,row_normalized h3,FiniteLaw.expect_const,sub_self]

private theorem row_variance (h3 : p%4=3) (e : Arc p) :
    (FiniteLaw.uniform (ZMod p)).expect (fun a => (K e a-1)^2) = (3*(p:ℝ)-1)/(p+1) := by
  have hh (a : ZMod p) : (K e a-1)^2 = (4*(p:ℝ)/(p+1)-2)*K e a+1 := by
    unfold K
    split_ifs <;> ring
  simp_rw [hh]
  rw [FiniteLaw.expect_add,FiniteLaw.expect_const_mul,row_normalized h3,FiniteLaw.expect_const]
  field_simp
  ring

private theorem affine_chi (α β x y : ZMod p) (hα : quadraticChar (ZMod p) α = 1) :
    quadraticChar (ZMod p) (α*x+β-(α*y+β)) = quadraticChar (ZMod p) (x-y) := by
  rw [show α*x+β-(α*y+β) = α*(x-y) by ring,map_mul,hα,one_mul]

private noncomputable def move (α β : ZMod p) (hα : quadraticChar (ZMod p) α = 1) : Arc p ≃ Arc p := by
  let m (e : Arc p) : Arc p := ⟨(α*e.val.1+β,α*e.val.2+β),(affine_chi α β _ _ hα).trans e.property⟩
  have ha : α ≠ 0 := by rintro rfl; simp at hα
  apply Equiv.ofBijective m
  apply Finite.injective_iff_bijective.mp
  intro a b he
  have h := congrArg Subtype.val he
  apply Subtype.ext
  apply Prod.ext
  · exact mul_left_cancel₀ ha (add_right_cancel (congrArg Prod.fst h))
  · exact mul_left_cancel₀ ha (add_right_cancel (congrArg Prod.snd h))

private theorem K_move (α β : ZMod p) (hα : quadraticChar (ZMod p) α = 1) (e : Arc p) (a : ZMod p) :
    K (move α β hα e) (α*a+β) = K e a := by
  unfold K incident
  change (if quadraticChar _ (α*a+β-(α*e.val.2+β)) = 1 ∧ quadraticChar _ (α*e.val.1+β-(α*a+β)) = 1 then _ else _) = _
  rw [affine_chi α β _ _ hα,affine_chi α β _ _ hα]

/-- The marginal on the distinguished point is also uniform. -/
theorem column_normalized (h3 : p%4=3) (a : ZMod p) :
    (arcLaw p).expect (fun e => K e a) = 1 := by
  have shift (b : ZMod p) : (arcLaw p).expect (fun e => K e b) = (arcLaw p).expect (fun e => K e a) := by
    unfold arcLaw
    rw [FiniteLaw.expect_uniform,FiniteLaw.expect_uniform]
    congr 1
    rw [← Equiv.sum_comp (move 1 (b-a) (map_one _))]
    refine sum_congr rfl fun e _ => ?_
    convert K_move 1 (b-a) (map_one _) e a using 1
    congr 1
    ring
  calc _ = (FiniteLaw.uniform (ZMod p)).expect (fun b => (arcLaw p).expect (fun e => K e b)) := by
        simp only [shift,FiniteLaw.expect_const]
       _ = _ := by rw [Cuts.expect_comm]; simp only [row_normalized h3,FiniteLaw.expect_const]

private noncomputable abbrev centK (e : Arc p) (a : ZMod p) := K e a-1
private noncomputable abbrev gram (a b : ZMod p) := gramKer (arcLaw p) centK centK a b

private theorem gram_move (α β : ZMod p) (hα : quadraticChar (ZMod p) α = 1) (a b : ZMod p) :
    gram (α*a+β) (α*b+β) = gram a b := by
  unfold gram gramKer arcLaw
  rw [FiniteLaw.expect_uniform,FiniteLaw.expect_uniform]
  congr 1
  rw [← Equiv.sum_comp (move α β hα)]
  exact sum_congr rfl fun e _ => by simp only [centK,K_move]

private theorem gram_diag (a : ZMod p) : gram a a = gram (0:ZMod p) 0 := by
  have h := (gram_move 1 (-a) (map_one _) a a).symm
  rw [show (1:ZMod p)*a + -a = 0 by rw [one_mul]; exact add_neg_cancel a] at h
  exact h

private theorem gram_off (h3 : p%4=3) {a b : ZMod p} (hab : a ≠ b) : gram a b = gram (0:ZMod p) 1 := by
  apply L20Cap.pair_const (JointRows.PaleyGauss.chi_neg_one h3) gram_move _ hab zero_ne_one
  intro x y
  exact (arcLaw p).expect_congr fun e => mul_comm _ _

private theorem gram_trace (h3 : p%4=3) : gram (0:ZMod p) 0 = (3*(p:ℝ)-1)/(p+1) := by
  calc
    _ = (FiniteLaw.uniform (ZMod p)).expect (fun z => gram z z) := by
      simp only [gram_diag,FiniteLaw.expect_const]
    _ = (arcLaw p).expect (fun e => (FiniteLaw.uniform (ZMod p)).expect (fun z => centK e z^2)) := by
      unfold gram gramKer
      rw [Cuts.expect_comm]
      exact (arcLaw p).expect_congr fun _ => (FiniteLaw.uniform (ZMod p)).expect_congr fun _ => (pow_two _).symm
    _ = _ := by simp only [centK,row_variance h3,FiniteLaw.expect_const]

/-- Exact normalized squared singular value on the centered point space. -/
theorem centered_norm_sq (h3 : p%4=3) (f : ZMod p → ℝ)
    (hf : (FiniteLaw.uniform (ZMod p)).expect f = 0) :
    nrm (arcLaw p) (recOp (FiniteLaw.uniform (ZMod p)) K f)^2 =
      ((3*(p:ℝ)-1)/((p+1)*(p-1))) * nrm (FiniteLaw.uniform (ZMod p)) f^2 := by
  have hc : recOp (FiniteLaw.uniform (ZMod p)) K f = recOp (FiniteLaw.uniform (ZMod p)) centK f := by
    funext e
    simp only [recOp,centK,sub_mul,one_mul,FiniteLaw.expect_sub,hf,sub_zero]
  rw [hc,constantGram_centered_norm_sq (arcLaw p) centK (row_centered h3) gram_diag
    (fun _ _ h => gram_off h3 h) Fintype.one_lt_card f hf,gram_trace h3,ZMod.card,div_div]

theorem centered_norm (h3 : p%4=3) (f : ZMod p → ℝ) (hf : (FiniteLaw.uniform (ZMod p)).expect f = 0) :
    nrm (arcLaw p) (recOp (FiniteLaw.uniform (ZMod p)) K f) ≤
      Real.sqrt (3/(p:ℝ)) * nrm (FiniteLaw.uniform (ZMod p)) f := by
  have hp : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have h0 : (0:ℝ) < p := by linarith
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [centered_norm_sq h3 f hf,mul_pow,Real.sq_sqrt (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) h0]
  nlinarith only [hp]

end Sarkozy.RecordInduction.MiddleRoot.L10.Incidence
