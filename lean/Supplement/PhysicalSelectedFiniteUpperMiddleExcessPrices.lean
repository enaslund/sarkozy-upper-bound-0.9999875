module

public import Supplement.PhysicalProductionMiddleFrame
public import Supplement.PhysicalSelectedMiddleSkewArms

/-! Prices of the true middle CP4 packet after removing the two raw
fold and two raw matching tags on the skew side. The constant labels are
kept with their original coefficients on both polarities. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper.MiddleExcess

open Finset Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.MiddleRecords
  Sarkozy.SignedComponents Sarkozy.MiddleComparison Sarkozy.MiddleRefinement ChosenMiddle
open Classical
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 16384
set_option maxHeartbeats 700000

def reservedShare (α : ℝ) : ChangeType → MiddleTag → ℝ
  | .skew,.inl (.inl _) | .skew,.inl (.inr (.inl _)) => α
  | _,_ => 0

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {D : FrameData X} {acc : X → X → Prop} {E : Type} {Q : Queries E}

noncomputable def armMass (D : FrameData X) := D.P⁻¹*(D.W.w .D*D.r^2)

noncomputable def price (R : Replacements D acc Q) (e : ChangeType) (t : MiddleTag) :=
  R.piT t e-reservedShare (armMass D) e t

omit [Nonempty X] in
private theorem arm_nonneg : 0 ≤ armMass D :=
  mul_nonneg (inv_nonneg.mpr D.P_pos.le) (mul_nonneg (D.W.w_nonneg _) (sq_nonneg _))

theorem price_nonneg (R : Replacements D acc Q)
    (hf : ∀ j, (5/4:ℝ)*armMass D ≤ R.piT (.inl (.inl j)) .skew)
    (hm : ∀ j, armMass D ≤ R.piT (.inl (.inr (.inl j))) .skew)
    (e : ChangeType) (t : MiddleTag) : 0 ≤ price R e t := by
  cases e with
  | sym => simpa only [price,reservedShare,sub_zero] using R.piT_nonneg t .sym
  | skew =>
    rcases t with (j|j|s)|d
    · exact sub_nonneg.mpr ((le_mul_of_one_le_left arm_nonneg (by norm_num : (1:ℝ)≤5/4)).trans (hf j))
    · exact sub_nonneg.mpr (hm j)
    all_goals simpa only [price,reservedShare,sub_zero] using R.piT_nonneg _ .skew

omit [DecidableEq X] [Nonempty X] in
theorem sum_reserved (K : MiddleTag → SlotMeasure X) (α : ℝ) (e : ChangeType) :
    (∑t,reservedShare α e t • K t)=
      if e=.skew then α • ((∑j,K (.inl (.inl j)))+∑j,K (.inl (.inr (.inl j)))) else 0 := by
  cases e <;> simp only [Fintype.sum_sum_type,reservedShare,zero_smul,sum_const_zero,add_zero,
    smul_add,smul_sum,reduceCtorEq,ite_false,ite_true]

private theorem sum_constants (R : Replacements D acc Q) (e : ChangeType) :
    (∑t∈middleConstantTags,price R e t)=
    ∑k : PType.Pat .C,(R.piT (.inl (.inr (.inr (.inr k)))) e+R.piT (.inr (.inr (.inl k))) e) := by
  rw [middleConstantTags,Finset.sum_filter]
  cases e <;> simp only [Fintype.sum_sum_type,middleConstantTag,price,reservedShare,
    Bool.false_eq_true,ite_true,ite_false,sum_const_zero,sub_zero,zero_add,add_zero,sum_add_distrib]

private theorem under_univ {J K : Type} [Fintype J] [Fintype K] (f : J ↪ K) (g : K → ℝ) (hg : ∀ k,0 ≤ g k) :
    ∑j,g (f j) ≤ ∑k,g k := by
  rw [←sum_map]
  exact sum_le_univ_sum_of_nonneg hg

private def deletedMerge : PType.Pat .R ↪ MiddleTag :=
  ⟨fun j=>.inr (.inl j),fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩

/-- Numerical controls only on local dimensionless weights suffice. -/
theorem fraction (R : Replacements D acc Q) (rmax : D.r ≤ 1/4000)
    (hr : 0 < D.r) (vR : 10 ≤ D.W.v .R) (wD : 5 ≤ D.W.w .D)
    (wC : D.W.w .C ≤ 90) (vC : D.W.v .C ≤ 12)
    (hf : ∀ j, (5/4:ℝ)*armMass D ≤ R.piT (.inl (.inl j)) .skew)
    (hm : ∀ j, armMass D ≤ R.piT (.inl (.inr (.inl j))) .skew)
    (hcs : ∀ k, R.N (.inr (.inr (.inr k))) .sym ≤ 4*D.r^2)
    (hca : ∀ k, R.N (.inr (.inr (.inr k))) .skew ≤ 2*D.r)
    (e : ChangeType) :
    (∑t∈middleConstantTags,price R e t)/(∑t,price R e t) ≤ 205/1000000 := by
  let s := D.P⁻¹*D.r^3
  have sp : 0 < s := mul_pos (inv_pos.mpr D.P_pos) (pow_pos hr _)
  have hpos := price_nonneg R hf hm e
  have ct : (Fintype.card (PType.Pat .C) : ℝ)=2 := by rw [PType.card_pat]; norm_num [PType.mult]
  have rt : (Fintype.card (PType.Pat .R) : ℝ)=6 := by rw [PType.card_pat]; norm_num [PType.mult]
  let cc (k : PType.Pat .C) := R.N (.inr (.inr (.inr k))) e
  have ctprice (k : PType.Pat .C) : R.piT (.inl (.inr (.inr (.inr k)))) e=s*(D.W.w .C*cc k) := by
    change D.P⁻¹*(D.W.w .C*D.r^3)*cc k=(D.P⁻¹*D.r^3)*(D.W.w .C*cc k)
    ring
  cases e with
  | sym =>
    have pdel (k : PType.Pat .C) : R.piT (.inr (.inr (.inl k))) .sym=s*(D.W.v .C*D.r) := by
      have q : 0 ≤ D.P⁻¹*(D.W.v .C*D.r^4) := mul_nonneg (inv_nonneg.mpr D.P_pos.le) (mul_nonneg (D.W.v_nonneg _) (pow_nonneg hr.le _))
      change |D.P⁻¹*(D.W.v .C*D.r^4)|=_
      rw [abs_of_nonneg q];dsimp only [s];ring
    have cr (k : PType.Pat .C) : D.W.w .C*cc k ≤ 90*(4*(1/4000:ℝ)^2) :=
      mul_le_mul wC ((hcs k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le rmax 2) (by norm_num)))
        (R.N_nonneg _ _) (by norm_num)
    have cv : D.W.v .C*D.r ≤ 12*(1/4000:ℝ) := mul_le_mul vC rmax hr.le (by norm_num)
    have small (k : PType.Pat .C) : R.piT (.inl (.inr (.inr (.inr k)))) .sym+R.piT (.inr (.inr (.inl k))) .sym ≤ s*(31/10000) := by
      rw [ctprice,pdel,←mul_add]
      exact mul_le_mul_of_nonneg_left ((add_le_add (cr k) cv).trans (by norm_num)) sp.le
    have bad := sum_le_sum (s:=univ) (fun k _ => small k)
    rw [sum_const,card_univ,nsmul_eq_mul,ct,←sum_constants] at bad
    have pd (j : PType.Pat .R) : price R .sym (deletedMerge j)=s*D.W.v .R := by
      have q : 0 ≤ D.P⁻¹*(D.W.v .R*D.r^3) := mul_nonneg (inv_nonneg.mpr D.P_pos.le) (mul_nonneg (D.W.v_nonneg _) (pow_nonneg hr.le _))
      change |D.P⁻¹*(D.W.v .R*D.r^3)|-0=_
      rw [abs_of_nonneg q,sub_zero];dsimp only [s];ring
    have good := under_univ deletedMerge (price R .sym) hpos
    simp only [pd,sum_const,card_univ,nsmul_eq_mul,rt] at good
    have floor : s*60 ≤ ∑t,price R .sym t := (by nlinarith only [mul_le_mul_of_nonneg_left vR sp.le] : s*60≤6*(s*D.W.v .R)).trans good
    rw [div_le_iff₀ (lt_of_lt_of_le (mul_pos sp (by norm_num : (0:ℝ)<60)) floor)]
    linarith only [bad,floor,sp]
  | skew =>
    have small (k : PType.Pat .C) : R.piT (.inl (.inr (.inr (.inr k)))) .skew+R.piT (.inr (.inr (.inl k))) .skew ≤ s*(9/200) := by
      rw [ctprice,show R.piT (.inr (.inr (.inl k))) .skew=0 from rfl,add_zero]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul wC ((hca k).trans (mul_le_mul_of_nonneg_left rmax (by norm_num)))
        (R.N_nonneg _ _) (by norm_num)).trans (by norm_num)) sp.le
    have bad := sum_le_sum (s:=univ) (fun k _ => small k)
    rw [sum_const,card_univ,nsmul_eq_mul,ct,←sum_constants] at bad
    have q := hf 0
    have arm := single_le_sum (f:=price R .skew) (fun j _ => hpos j) (mem_univ (.inl (.inl (0:Fin 2))))
    change R.piT (.inl (.inl 0)) .skew-armMass D ≤ _ at arm
    have cost : s*5000 ≤ armMass D/4 := by
      have unit : D.r*20000 ≤ D.W.w .D := (by linarith only [rmax] : D.r*20000 ≤ 5).trans wD
      have w := mul_le_mul_of_nonneg_left unit (mul_nonneg (inv_nonneg.mpr D.P_pos.le) (sq_nonneg D.r))
      dsimp only [s,armMass]; nlinarith only [w]
    have floor : s*5000 ≤ ∑t,price R .skew t := by linarith only [q,arm,cost]
    rw [div_le_iff₀ (lt_of_lt_of_le (mul_pos sp (by norm_num : (0:ℝ)<5000)) floor)]
    linarith only [bad,floor,sp]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper.MiddleExcess
