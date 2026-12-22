module

public import Supplement.SelectedMiddleCoherentMoments

/-! Prediction of a core star through an accepting rectangle. The two
fixed outer labels can contribute exceptional values. Away from them,
rotation reduces the estimate to the two distinct-pair moments. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.PositiveRoots Sarkozy.SpectralC.TwoLabel Sarkozy.Labellings
open Sarkozy.Recentering Sarkozy.SpectralD CoreFibre PairTransform
variable {p : ℕ} [Fact p.Prime]

def hits (a : ZMod p×ZMod p) (z : ZMod p) : Prop := a.1=z ∨ a.2=z
instance (a : ZMod p×ZMod p) (z : ZMod p) : Decidable (hits a z) := inferInstanceAs (Decidable (_∨_))

omit [Fact p.Prime] in
theorem outside (side : Bool) (a b : ZMod p×ZMod p) (z : ZMod p) (ha : ¬hits a z) (hb : ¬hits b z) :
    z∉univ.image (marks side a b) := by
  rintro h
  obtain ⟨i,_,hi⟩ := mem_image.mp h
  cases side <;> fin_cases i <;> first | exact ha (Or.inl hi) | exact ha (Or.inr hi) | exact hb (Or.inl hi) | exact hb (Or.inr hi)

variable [Nonempty (PairT (ZMod p))]

theorem hits_mass (z : ZMod p) : pairLaw.expect (fun a : PairT (ZMod p) => if hits a.val z then (1:ℝ) else 0) ≤ 2*(p:ℝ)⁻¹ := by
  let f (u : ZMod p) : ℝ := if u=z then 1 else 0
  apply (pairLaw.expect_mono (fun a => show (if hits a.val z then (1:ℝ) else 0) ≤ f a.val.1+f a.val.2 by
    by_cases u : a.val.1=z <;> by_cases v : a.val.2=z <;> norm_num [f,hits,u,v])).trans
  rw [FiniteLaw.expect_add,pairLaw_expect (fun a => f a.1),pairLaw_expect (fun a => f a.2)]
  have p1 : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have p0 : (p:ℝ)≠0 := by linarith
  have hp1 : (p:ℝ)-1≠0 := by linarith
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,←mul_sum,f,sum_ite_eq',mem_univ,ite_true]
  field_simp
  ring_nf
  norm_num

theorem free_factor (side : Bool) (a b : PairT (ZMod p)) (S : Finset (Fin 4)) (z : ZMod p) :
    freeMass side b a (fun C => StarMatrix.psi S z C)=
      if h : Adm (marks side a.val b.val) then
        factors (fourMode side S) a.val z*privateMoment (fourMode (!side) S) ⟨_,h⟩ z else 0 := by
  unfold freeMass
  split
  · rw [privateMoment,←FiniteLaw.expect_const_mul]
    apply pairLaw.expect_congr; intro s
    dsimp only; rw [four_factors]; ring
  · rfl

noncomputable def corePrice (m : Mode) (p : ℕ) : ℝ :=
  if strength m=2 then 20000*rad p^2 else 600*rad p

variable [Nonempty (CoreT (ZMod p))]

noncomputable def coreMoment (S : Finset (Fin 4)) (b : PairT (ZMod p)) (z : ZMod p) :=
  coreLaw.expect (fun C => Rk C b*StarMatrix.psi S z C.val)

theorem core_abs (hp : 2^45 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (S : Finset (Fin 4)) (b : PairT (ZMod p)) (z : ZMod p) : |coreMoment S b z| ≤ 101/100 := by
  have R (C : CoreT (ZMod p)) := CoherentFrame.Rk_nonneg_actual h3 C b
  have A := coreLaw.expect_mono (fun C => show |Rk C b*StarMatrix.psi S z C.val| ≤ Rk C b by
    rw [abs_mul,abs_of_nonneg (R C)]
    exact mul_le_of_le_one_right (R C) (abs_prod_chiRe_le S C.val z))
  have B := adj_one (JointRows.PaleyGauss.chi_neg_one h3) b
  simp only [recAdj,mul_one] at B
  apply ((coreLaw.abs_expect_le _).trans A).trans
  rw [B]
  have E := coreLaw.expect_mono (fun C => (le_abs_self _).trans (rowMass_abs (by omega : 2^30 ≤ p) h3 w C))
  rw [FiniteLaw.expect_const] at E
  change _ ≤ 1+23*rad p at E
  exact E.trans (by linarith only [rad_small hp])

theorem core_off (hp : 2^45 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (side : Bool)
    (S : Finset (Fin 4)) (hm : 0<strength (fourMode (!side) S)) (b : PairT (ZMod p)) (z : ZMod p)
    (hz : ¬hits b.val z) : |coreMoment S b z| ≤ corePrice (fourMode (!side) S) p := by
  let m := fourMode (!side) S
  let P := privatePrice m p
  have r0 : 0 < rad p := rad_pos
  have rs := rad_small hp
  have Q : rad p^2 ≤ rad p := by nlinarith only [mul_nonneg r0.le (show 0 ≤ 1-rad p by linarith only [rs])]
  have P0 : 0 ≤ P := by dsimp only [P,privatePrice]; split <;> positivity
  have point (a : PairT (ZMod p)) : |freeMass side b a (fun C => StarMatrix.psi S z C)| ≤
      P+(101/100)*(if hits a.val z then 1 else 0) := by
    rw [free_factor]
    by_cases h : Adm (marks side a.val b.val)
    · rw [dite_eq_left h,abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) (factors_abs ..)).trans
      by_cases ha : hits a.val z
      · simp only [ha,ite_true,mul_one]
        exact (private_abs hp h3 w _ _ _).trans (le_add_of_nonneg_left P0)
      · simp only [ha,ite_false,mul_zero,add_zero]
        exact private_off hp h3 w _ hm _ z (outside side a.val b.val z ha hz)
    · simp only [dite_eq_right h,abs_zero]
      split <;> linarith only [P0]
  have ratio0 : 0 ≤ fibreRatio p := by unfold fibreRatio; positivity
  have hbase := (pairLaw.abs_expect_le _).trans (pairLaw.expect_mono point)
  rw [FiniteLaw.expect_add,FiniteLaw.expect_const,FiniteLaw.expect_const_mul] at hbase
  have mass := hits_mass z
  have bounds := mul_le_mul (ratio_upper (by omega : 2^30 ≤ p) h3) hbase (abs_nonneg _) (by norm_num)
  rw [coreMoment,rotated h3 side,abs_mul,abs_of_nonneg ratio0]
  apply bounds.trans
  change _ ≤ corePrice m p
  simp only [P,privatePrice,corePrice]
  rw [rad_sq] at mass
  split_ifs <;> linarith only [mass,Q,sq_nonneg (rad p)]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
