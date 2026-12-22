module

public import Supplement.SelectedMiddleL20TiltSquare
public import Sarkozy.PositiveRoots.CoherentSoftBound

/-! On a pair-score spike the opposite unordered pair is prescribed. Its
weighted mass uses one bounded rectangle and one integrated rectangle. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
open Finset Sarkozy.L20Cap Sarkozy.PartV Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.Recentering
open Sarkozy.PositiveRoots.CoherentFrame
open Protected.PrivatePin (fullLaw)

variable {p : ℕ} [Fact p.Prime]

def obj (j : Fin 3) (x : Full p) : PairT (ZMod p) := ![aPr x.1,x.2,cPr x.1] j

theorem obj_val (j : Fin 3) (x : Full p) : (obj j x).val = objects x j := by fin_cases j <;> rfl

def matchPair (a b : PairT (ZMod p)) : Prop := b = a ∨ b = swapPair a

instance (a b : PairT (ZMod p)) : Decidable (matchPair a b) := by unfold matchPair; infer_instance

def spike (j : Fin 3) (x y : Full p) : Prop := matchPair (obj j x) (obj (Fin.rev j) y)

instance (j : Fin 3) (x y : Full p) : Decidable (spike j x y) := by unfold spike; infer_instance

theorem spike_swap (j : Fin 3) (x y : Full p) : spike j x y ↔ spike (Fin.rev j) y x := by
  unfold spike matchPair
  rw [Fin.rev_rev]
  constructor <;> rintro (h|h)
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h]; rfl)
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h]; rfl)

theorem abs_score_ordinary (j : Fin 3) (x y : Full p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (h : ¬spike j x y) : |score j x y| ≤ 2+1/Real.sqrt p := by
  let a := obj j x
  let b := obj (Fin.rev j) y
  have hh : ¬(b.val=a.val ∨ b.val=a.val.swap) := by
    rintro (e|e)
    · exact h (Or.inl (Subtype.ext e))
    · exact h (Or.inr (Subtype.ext e))
  have B := Tilt.ordinary_score (by rw [ZMod.ringChar_zmod_n]; omega : ringChar (ZMod p)≠2) w a.property b.property hh
  simpa only [ZMod.card,Prod.mk.eta,a,b,obj_val,score,chamberScore] using B

theorem disjoint_no_spike (j : Fin 3) (x y : Full p) (hd : Disj x y) : ¬spike j x y := by
  have ht (j : Fin 3) (z : Full p) : (obj j z).val.1=labels z (![0,2,4] j) ∧
      (obj j z).val.2=labels z (![1,3,5] j) := by fin_cases j <;> exact ⟨rfl,rfl⟩
  rintro (h|h)
  · have he := congrArg (fun b : PairT (ZMod p) => b.val.1) h
    rw [(ht _ _).1,(ht _ _).1] at he
    exact hd _ _ he.symm
  · have he := congrArg (fun b : PairT (ZMod p) => b.val.1) h
    change (obj (Fin.rev j) y).val.1=(obj j x).val.2 at he
    rw [(ht _ _).1,(ht _ _).2] at he
    exact hd _ _ he.symm

theorem score_on_support (j : Fin 3) (x y : Full p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (h : 0<K0 x y) : |score j x y| ≤ 2+1/Real.sqrt p := by
  apply abs_score_ordinary j x y h3 w
  apply disjoint_no_spike
  by_contra hn
  simp [K0,hn] at h

theorem abs_score_spike (j : Fin 3) (x y : Full p) (hs : spike j x y) :
    |score j x y| ≤ Real.sqrt p := by
  let a := obj j x
  let b := obj (Fin.rev j) y
  change |pairScore (objects x j) (objects y (Fin.rev j))| ≤ _
  rw [←obj_val,←obj_val]
  change |pairScore a.val b.val| ≤ _
  have e : pairScore a.val b.val = pairScore a.val a.val := by
    rcases hs with h|h
    · change b=a at h; rw [h]
    · change b=swapPair a at h; rw [h]; exact Tilt.score_swap _ _
  have B := Tilt.spike_score a.property
  rw [e,B,ZMod.card]
  have hp : (2:ℝ)≤p := by exact_mod_cast (Fact.out (p:=p.Prime)).two_le
  have hr : 0<Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
  rw [abs_of_nonneg (by positivity : 0≤((p:ℝ)-2)/Real.sqrt p),div_le_iff₀ hr,Real.mul_self_sqrt (by positivity)]
  linarith

variable [Nonempty (PairT (ZMod p))]

theorem matched_mass (a : PairT (ZMod p)) :
    pairLaw.expect (fun b => if matchPair a b then (1:ℝ) else 0) ≤ 2/((p:ℝ)*(p-1)) := by
  have h := (pairLaw (F:=ZMod p)).expect_mono (fun b => show (if matchPair a b then (1:ℝ) else 0) ≤
    (if b=a then (1:ℝ) else 0)+(if b=swapPair a then 1 else 0) from by
      unfold matchPair; split_ifs <;> simp_all)
  have one (b : PairT (ZMod p)) : pairLaw.expect (fun t => if t=b then (1:ℝ) else 0) = 1/((p:ℝ)*(p-1)) := by
    rw [pairLaw,FiniteLaw.expect_uniform,sum_ite_eq',card_pairT,ZMod.card]; simp
  rw [FiniteLaw.expect_add,one,one] at h
  exact h.trans_eq (by ring)

variable [Nonempty (CoreT (ZMod p))]

omit [Nonempty (PairT (ZMod p))] [Nonempty (CoreT (ZMod p))] in
private theorem R_le (h3 : p%4=3) (C : CoreT (ZMod p)) (b : PairT (ZMod p)) : Rk C b≤256 := by
  nlinarith only [Rk_sq (JointRows.PaleyGauss.chi_neg_one h3) C b,sq_nonneg (Rk C b-256)]

noncomputable def spikePrice (p : ℕ) [Fact p.Prime] :=
  256*rectangleMassUpper p*(2/((p:ℝ)*(p-1)))

private theorem core_spike (x : Full p) (a : PairT (ZMod p)) (pr : CoreT (ZMod p)→PairT (ZMod p))
    (hw : ∀ g : PairT (ZMod p)→ℝ,coreLaw.expect (fun C => g (pr C))=pairLaw.expect g)
    (h3 : p%4=3) (w : WeilBound (ZMod p)) :
    (fullLaw p).expect (fun y => if matchPair a (pr y.1) then Ksoft x y else 0) ≤ spikePrice p := by
  have hF : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hr : rmass x.1 ≤ rectangleMassUpper p := by
    simpa only [rectangleMassUpper,ZMod.card] using rmass_le (JointRows.PaleyGauss.chi_neg_one h3) hF w x.1
  let ind (b : PairT (ZMod p)) := if matchPair a b then (1:ℝ) else 0
  have em (C : CoreT (ZMod p)) : pairLaw.expect (fun b => if matchPair a (pr C) then Ksoft x (C,b) else 0)
      ≤ 256*rectangleMassUpper p*ind (pr C) := by
    by_cases hm : matchPair a (pr C)
    · simp only [hm,ite_true,Ksoft,FiniteLaw.expect_mul_const,ind,mul_one]
      exact (mul_le_mul hr (R_le h3 _ _) (Rk_nonneg_actual h3 _ _) rectangleMassUpper_nonneg).trans_eq (mul_comm _ _)
    · simp [hm,ind]
  rw [fullLaw,FiniteLaw.expect_product]
  apply (coreLaw.expect_mono em).trans
  rw [FiniteLaw.expect_const_mul,hw ind]
  exact mul_le_mul_of_nonneg_left (matched_mass a) (mul_nonneg (by norm_num) rectangleMassUpper_nonneg)

private theorem private_spike (x : Full p) (a : PairT (ZMod p)) (h3 : p%4=3) (w : WeilBound (ZMod p)) :
    (fullLaw p).expect (fun y => if matchPair a y.2 then Ksoft x y else 0) ≤ spikePrice p := by
  have hF : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hr (C : CoreT (ZMod p)) : rmass C ≤ rectangleMassUpper p := by
    simpa only [rectangleMassUpper,ZMod.card] using rmass_le (JointRows.PaleyGauss.chi_neg_one h3) hF w C
  have hc : coreLaw.expect (fun C => Rk C x.2) ≤ rectangleMassUpper p := by
    have E := adj_one (JointRows.PaleyGauss.chi_neg_one h3) x.2
    simp only [recAdj,mul_one] at E
    rw [E]; exact coreLaw.expect_le_const hr
  let D := 2/((p:ℝ)*(p-1))
  have em (C : CoreT (ZMod p)) : pairLaw.expect (fun b => if matchPair a b then Ksoft x (C,b) else 0)
      ≤ (256*D)*Rk C x.2 := by
    have R := Rk_nonneg_actual h3 C x.2
    have E := pairLaw.expect_mono (fun b => show (if matchPair a b then Ksoft x (C,b) else 0) ≤
        (256*(if matchPair a b then 1 else 0))*Rk C x.2 from by
      split_ifs <;> simp only [mul_one,mul_zero,zero_mul,Ksoft]
      · exact mul_le_mul_of_nonneg_right (R_le h3 _ _) R
      · exact le_rfl)
    rw [FiniteLaw.expect_mul_const,FiniteLaw.expect_const_mul] at E
    exact E.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (matched_mass a) (by norm_num)) R)
  rw [fullLaw,FiniteLaw.expect_product]
  have hd : 0≤D := by
    have h : (1:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).one_lt
    unfold D; positivity
  exact (coreLaw.expect_mono em).trans (by rw [FiniteLaw.expect_const_mul]; exact
    (mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num) hd)).trans_eq (by unfold spikePrice D; ring))

theorem spike_row (j : Fin 3) (x : Full p) (h3 : p%4=3) (w : WeilBound (ZMod p)) :
    (fullLaw p).expect (fun y => if spike j x y then Ksoft x y else 0) ≤ spikePrice p := by
  have hm := JointRows.PaleyGauss.chi_neg_one h3
  fin_cases j
  · exact core_spike x _ cPr (core_marginal hm cPr (fun _ => cPr_affine) _ cPr_swap) h3 w
  · exact private_spike x _ h3 w
  · exact core_spike x _ aPr (core_marginal hm aPr (fun _ => aPr_affine) _ aPr_swap) h3 w

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
