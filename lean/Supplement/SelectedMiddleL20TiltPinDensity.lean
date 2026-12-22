module

public import Supplement.SelectedMiddleL20TiltFibreIdentity
public import Supplement.SelectedMiddleL20TiltPrediction

/-! The exact pair marginal of an accepting rectangle with its external
pair fixed. The factor which multiplies the product of two two-mark
indicators retains the finite-population correction. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.CoreFibre
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.SpectralC.TwoLabel
open Sarkozy.Labellings PairTransform
variable {p : ℕ} [Fact p.Prime]

def direction (side : Bool) : ℝ := if side then -1 else 1

noncomputable def neighbour (side : Bool) (b : PairT (ZMod p)) (u : ZMod p) : ℝ :=
  if chi (u-b.val.1)=direction side ∧ chi (u-b.val.2)=direction side then 4 else 0

theorem gate (h3 : p%4=3) (side : Bool) (b a : PairT (ZMod p)) :
    productWeight (neighbour side b) a=if Adm (marks side a.val b.val) then 16 else 0 := by
  have rev (u v : ZMod p) : chi (u-v)=1 ↔ chi (v-u)= -1 := by
    rw [chi_sub_comm (JointRows.PaleyGauss.chi_neg_one h3) u v]; constructor <;> intro h <;> linarith
  have ha : a.val.1≠a.val.2 := a.property
  have hb : b.val.1≠b.val.2 := b.property
  cases side
  · change productWeight (neighbour false b) a=if Adm (quad b.val a.val) then 16 else 0
    simp only [productWeight,neighbour,direction,Bool.false_eq_true,ite_false]
    split_ifs <;> norm_num <;> simp only [adm_iff,arrows] at * <;> tauto
  · change productWeight (neighbour true b) a=if Adm (quad a.val b.val) then 16 else 0
    simp only [productWeight,neighbour,direction,ite_true]
    split_ifs <;> norm_num <;> simp only [adm_iff,arrows,
      rev (b.val.1) _,rev (b.val.2) _] at * <;> tauto

noncomputable def pinCorrection (side : Bool) (b a : PairT (ZMod p)) :=
  let V := marks side a.val b.val
  let q := (p:ℝ)⁻¹
  (Kbar V^2-16*q*Kbar V)/((1-3*q)*(1-7*q))

noncomputable def density (side : Bool) (b a : PairT (ZMod p)) :=
  productWeight (neighbour side b) a*pinCorrection side b a

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem pin_weight (hp : 7<p) (h3 : p%4=3) (side : Bool) (b a : PairT (ZMod p)) :
    coreLaw.expect (fun C => if corePair side C=a then Rk C b else 0) = pairLaw.weight a*density side b a := by
  rw [pin_eq h3,density,gate h3]
  by_cases h : Adm (marks side a.val b.val)
  · simp only [h,ite_true]
    change _ = (Fintype.card (PairT (ZMod p)):ℝ)⁻¹ * _
    rw [card_pairT,ZMod.card]
    have c := card_coreT (p:=p) h3
    have h7 : (7:ℝ)<p := by exact_mod_cast hp
    have p0 : (p:ℝ)≠0 := by linarith
    have p1 : (p:ℝ)-1≠0 := by linarith
    have p3 : (p:ℝ)-3≠0 := by linarith
    have p7 : (p:ℝ)-7≠0 := by linarith
    have ce : (Fintype.card (CoreT (ZMod p)):ℝ)=(p:ℝ)*(p-1)*(p-3)*(p-7)/16 := by linarith only [c]
    rw [ce,pinCorrection]
    field_simp
  · simp [h]

theorem pushforward (hp : 7<p) (h3 : p%4=3) (side : Bool) (b : PairT (ZMod p)) (g : PairT (ZMod p)→ℝ) :
    coreLaw.expect (fun C => Rk C b*g (corePair side C))=pairLaw.expect (fun a => density side b a*g a) := by
  classical
  have e (C : CoreT (ZMod p)) : Rk C b*g (corePair side C)=
      ∑ a : PairT (ZMod p),(if corePair side C=a then Rk C b else 0)*g a := by
    simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [funext e,L20Cap.expect_sum']
  simp only [FiniteLaw.expect_mul_const,pin_weight hp h3]
  unfold FiniteLaw.expect
  exact sum_congr rfl fun a _ => by ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.CoreFibre
