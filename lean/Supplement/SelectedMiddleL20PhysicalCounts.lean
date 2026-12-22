module

public import Supplement.SelectedMiddleL20OddReflection
public import Supplement.SelectedMiddleL20OddAtoms
public import Supplement.SelectedMiddleL20Even

/-! The normalized sandwich for the actual number of root completions. All
four odd coordinates are bounded by the paper's per-value constant. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Completions
open Finset Sarkozy.Labellings Sarkozy.L20Cap Sarkozy.Variance.RootMarginal
variable {p : ℕ} [Fact p.Prime]
variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable abbrev q (p : ℕ) : ℝ := 1 / (p:ℝ)
noncomputable abbrev r (p : ℕ) : ℝ := 1 / Real.sqrt p

omit [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem factors (hp : 4096≤p) : LowerFactors (q p) (r p) := by
  have hP : (4096:ℝ)≤p := by exact_mod_cast hp
  have hP0 : (0:ℝ)<p := by linarith
  have hR : 64≤Real.sqrt p := (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith)
  apply rootMarginal_lowerFactors_mono (q':=1/4096) (r':=1/64) (by positivity)
    (by positivity) (one_div_le_one_div_of_le (by norm_num) hP)
    (one_div_le_one_div_of_le (by norm_num) hR)
  norm_num [LowerFactors,upsTimes,aP,upsPlus,upsMinus]

theorem per_label (h3 : p%4=3) (hp : 4096≤p) (w : WeilBound (ZMod p)) (b : PairT (ZMod p))
    (k : Fin 4) (v : ZMod p) :
    (((odd b).filter fun C => C.val k=v).card:ℝ)≤aP (q p) (r p)*(odd b).card := by
  have h := (factors hp).1
  have hm := JointRows.PaleyGauss.chi_neg_one h3
  have he := odd_card hm (Odd.negPair b) b
  fin_cases k
  · exact Odd.front_atom h3 (by omega) w b rfl rfl h false v
  · exact Odd.front_atom h3 (by omega) w b rfl rfl h true v
  · calc
      _ = (((odd (Odd.negPair b)).filter fun C => C.val (Odd.flip 2)= -v).card:ℝ) :=
        congrArg Nat.cast (Odd.reverse_slice hm b 2 v)
      _ ≤ _ := (Odd.front_atom h3 (by omega) w (Odd.negPair b) rfl rfl h false (-v)).trans_eq
        (congrArg (fun n : ℕ => aP (q p) (r p)*(n:ℝ)) he)
  · calc
      _ = (((odd (Odd.negPair b)).filter fun C => C.val (Odd.flip 3)= -v).card:ℝ) :=
        congrArg Nat.cast (Odd.reverse_slice hm b 3 v)
      _ ≤ _ := (Odd.front_atom h3 (by omega) w (Odd.negPair b) rfl rfl h true (-v)).trans_eq
        (congrArg (fun n : ℕ => aP (q p) (r p)*(n:ℝ)) he)

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem odd_pos (h3 : p%4=3) (hp : 4096≤p) (w : WeilBound (ZMod p)) (b : PairT (ZMod p)) :
    0<((odd b).card:ℝ) := by
  have hP : (4096:ℝ)≤p := by exact_mod_cast hp
  have hP0 : (0:ℝ)<p := by linarith
  have h := (factors hp).1
  obtain ⟨_,d,e,_⟩ := rootMarginal_denoms_pos (q:=q p) (r:=r p)
    (by dsimp only [q]; positivity) (by dsimp only [r]; positivity) h
  have hk : 4*((Odd.successors b).card:ℝ)=(p:ℝ)-3 := by exact_mod_cast Odd.common_count h3 b
  have h1 : 0<((Odd.successors b).card:ℝ)-1 := by linarith
  have h0 : 0<((Odd.successors b).card:ℝ) := by linarith
  exact (mul_pos (mul_pos (mul_pos h0 h1) (sq_pos_of_pos (by positivity))) (mul_pos d e)).trans_le
    (Odd.total_lower h3 w b rfl rfl h)

noncomputable def statistic (b : PairT (ZMod p)) (x : Space p) : ℝ :=
  (count x:ℝ)/(((odd b).card:ℝ)*((p:ℝ)/16)^2)

theorem statistic_bounds (h3 : p%4=3) (hp : 4096≤p) (w : WeilBound (ZMod p)) (b : PairT (ZMod p))
    (x : Space p) :
    (1-24*aP (q p) (r p))*(((Even.choices x).card:ℝ)*((Even.choices x).card-1:ℝ)/((p:ℝ)/16)^2)≤ statistic b x ∧
    statistic b x≤ ((Even.choices x).card:ℝ)*((Even.choices x).card-1:ℝ)/((p:ℝ)/16)^2 := by
  have hP : (0:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
  have hZ := odd_pos h3 hp w b
  have hv : 0<((p:ℝ)/16)^2 := by positivity
  have H := count_bounds h3 (rootMarginal_aP_nonneg (q:=q p) (r:=r p) (by dsimp only [q]; positivity)
    (by dsimp only [r]; positivity) (factors hp).1) b x (per_label h3 hp w x.2)
  rw [Even.cardinal,Odd.card_offDiag_real] at H
  unfold statistic
  constructor
  · rw [le_div_iff₀ (mul_pos hZ hv)]
    convert H.1 using 1
    field_simp
  · rw [div_le_div_iff₀ (mul_pos hZ hv) hv]
    nlinarith only [mul_le_mul_of_nonneg_right H.2 hv.le]

end Sarkozy.RecordInduction.MiddleRoot.L20.Completions
