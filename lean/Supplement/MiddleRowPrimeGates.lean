module

public import Supplement.PhysicalBlocks

/-! The 66 middle row gates at the selected 570 log budget. The fold
coefficients are the upper Schur coefficients in
`refined_L570_source.json:middle.pieces[i].local.rows[j].correlations.F.coefficient.hi`,
rounded upward to fourteen decimal places. Matching uses the recorded
coefficient h. Each finite comparison uses the actual piece start and f. -/

@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRow

open Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.BlockSpecPaper.AllpData Sarkozy.BlockRows
  Sarkozy.MiddleRecords

inductive Layers | one | two

def oneFold : Fin 33 → ℕ :=
  ![100044880907592, 100042973826619, 100041147953380, 100039743387454, 100039399817617,
    100037726096988, 100034589313560, 100031713772477, 100029077648721, 100026660950864,
    100024445365678, 100022414115800, 100020551831078, 100018844427120, 100017278999166,
    100015843720702, 100014527754192, 100013321166970, 100012214855702, 100011200476440,
    100010270381371, 100009417560128, 100008635586605, 100007918570054, 100007261110372,
    100006658257023, 100006105471571, 100004316815236, 100003052246778, 100001526001145,
    100000762970013, 100000190736774, 100000033717539]

def twoFold : Fin 33 → ℕ :=
  ![400808754623034, 400774352372636, 400741418098029, 400716085205024, 400709888813522,
    400679704239432, 400623140932882, 400571296148913, 400523774452715, 400480213828276,
    400440282814877, 400403677889169, 400370121102594, 400339357855886, 400311154955898,
    400285298762911, 400261593560612, 400239860022689, 400219933836711, 400201664431442,
    400184913826709, 400169555567358, 400155473757762, 400142562174722, 400130723456923,
    400119868360620, 400109915081288, 400077710968484, 400054944588322, 400027469056948,
    400013733719279, 400003433278108, 400000606916199]

def foldCoeff (i : Fin 33) (j : Layers) : ℚ :=
  ((match j with | .one => oneFold i | .two => twoFold i) : ℕ) / (10^14 : ℚ)

def matchCoeff (i : Fin 33) : Layers → ℚ
  | .one => (allpRecord i).h₁
  | .two => (allpRecord i).h₂

def foldCap (i : Fin 33) : Layers → ℚ
  | .one => (allpRecord i).f₁
  | .two => (allpRecord i).f₂

def ratio (i : Fin 33) : Layers → ℚ
  | .one => let x : ℚ := pieceStart i; (x-1)/(x-3)
  | .two => let x : ℚ := pieceStart i; (x-3)*(x-7)/((x-11)*(x-15))

def logFloor (i : Fin 33) := logLower (pieceStart i) (allpLog2 i)

def count (i : Fin 33) : ℚ := 570 / logFloor i

def momentArg (i : Fin 33) (j : Layers) : ℚ := count i * (ratio i j - 1)^2

def logArg (i : Fin 33) (j : Layers) : ℚ := count i * (ratio i j - 1)

def variance (i : Fin 33) (j : Layers) : ℚ :=
  momentArg i j / (1 - momentArg i j)

def deviation (i : Fin 33) (j : Layers) : ℚ :=
  let q := variance i j
  ((Nat.sqrt (q.num.natAbs * 10^60 / q.den) + 1 : ℕ) : ℚ) / 10^30

def scale (i : Fin 33) : ℕ := (pieceStart i).sqrt + 1

private def Gate (i : Fin 33) (j : Layers) : Prop :=
  0 < logFloor i ∧ 2 ^ allpLog2 i ≤ pieceStart i ∧ 1 ≤ ratio i j ∧
    0 ≤ foldCoeff i j ∧ 0 ≤ matchCoeff i j ∧ logArg i j < 1 ∧ momentArg i j < 1 ∧
    0 ≤ deviation i j ∧ variance i j ≤ (deviation i j)^2 ∧
    pieceStart i ≤ (scale i)^2 ∧
    foldCoeff i j / (1 - logArg i j) +
      (2 * deviation i j + (deviation i j)^2) * scale i ≤ foldCap i j

private instance (i : Fin 33) (j : Layers) : Decidable (Gate i j) := by unfold Gate; infer_instance

private theorem gates (j : Layers) : ∀ i, Gate i j := by cases j <;> decide +kernel

private theorem exp_le_of_log_arg {x y : ℝ} (hxy : x ≤ y) (hy : y < 1) :
    Real.exp x ≤ 1 / (1-y) := by
  apply (Real.exp_le_exp.mpr hxy).trans
  rw [le_div_iff₀ (by linarith)]
  have hp : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-y)) (Real.exp_pos y).le]

/-- The square-root and exponential majorants for one row. -/
private theorem row_gate (i : Fin 33) (j : Layers) :
    RowGate (pieceStart i) (pieceLen i) (ratio i j) (foldCoeff i j) (matchCoeff i j)
      (foldCap i j) (matchCoeff i j) := by
  obtain ⟨hl,hk,hr,hf,_,ha,hb,hd,hv,hx,hcap⟩ := gates j i
  have hlog : (logFloor i : ℝ) ≤ Real.log (pieceStart i) := logLower_le hk
  have hlog0 : 0 < (logFloor i : ℝ) := by exact_mod_cast hl
  have hn : pieceLen i ≤ (count i : ℝ) := by
    unfold count pieceLen
    push_cast
    change 570 / Real.log (pieceStart i) ≤ 570 / (logFloor i : ℝ)
    exact div_le_div_of_nonneg_left (by norm_num) hlog0 hlog
  have hn0 : 0 ≤ pieceLen i := div_nonneg (Nat.cast_nonneg _) (hlog0.le.trans hlog)
  have hR : (1 : ℝ) ≤ ratio i j := by exact_mod_cast hr
  have hf' : (0 : ℝ) ≤ foldCoeff i j := by exact_mod_cast hf
  have hd' : (0 : ℝ) ≤ deviation i j := by exact_mod_cast hd
  have hA : (logArg i j : ℝ) < 1 := by exact_mod_cast ha
  have hB : (momentArg i j : ℝ) < 1 := by exact_mod_cast hb
  have hpow : (ratio i j : ℝ) ^ pieceLen i ≤ 1 / (1 - (logArg i j : ℝ)) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    apply exp_le_of_log_arg _ hA
    unfold logArg
    push_cast
    calc Real.log (ratio i j) * pieceLen i ≤ ((ratio i j : ℝ) - 1) * pieceLen i :=
          mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (by linarith)) hn0
      _ ≤ (count i : ℝ) * ((ratio i j : ℝ) - 1) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hn (by linarith)
  have hexp : Real.exp (pieceLen i * ((ratio i j : ℝ)-1)^2) ≤ 1 / (1 - (momentArg i j : ℝ)) := by
    apply exp_le_of_log_arg _ hB
    unfold momentArg
    push_cast
    exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)
  have hdev : upsAllow (pieceLen i) (ratio i j) ≤ (deviation i j : ℝ) := by
    apply Real.sqrt_le_iff.mpr ⟨hd', ?_⟩
    have hv' := (Rat.cast_le (K := ℝ)).mpr hv
    push_cast at hv'
    apply le_trans _ hv'
    unfold variance
    push_cast
    calc Real.exp _ - 1 ≤ 1 / (1 - (momentArg i j : ℝ)) - 1 := sub_le_sub_right hexp 1
      _ = _ := by field_simp [ne_of_gt (sub_pos.mpr hB)]; ring
  have hs : √(pieceStart i : ℝ) ≤ (scale i : ℝ) := by
    apply Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast hx
  have hdef := upsAllow_nonneg (pieceLen i) (ratio i j)
  constructor
  · calc _ ≤ (1 / (1 - (logArg i j : ℝ))) * (foldCoeff i j : ℝ) +
          (2 * (deviation i j : ℝ) + (deviation i j : ℝ)^2) * (scale i : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right hpow hf')
          (mul_le_mul (by nlinarith [sq_le_sq' (by linarith : -(deviation i j : ℝ) ≤
            upsAllow (pieceLen i) (ratio i j)) hdev]) hs (Real.sqrt_nonneg _) (by positivity))
      _ = (foldCoeff i j : ℝ)/(1-(logArg i j : ℝ)) +
          (2*(deviation i j : ℝ)+(deviation i j : ℝ)^2)*(scale i : ℝ) := by ring
      _ ≤ _ := by exact_mod_cast hcap
  · exact le_rfl

/-- Only the physical matching and fold correlations and the marginal density
comparison at each prime are required. -/
def PrimeRows (i : Fin 33) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 → pieceStart i ≤ p → p < pieceStop i →
    (∀ hE hF, RowPrimeCert (Fin 2) p hE hF (foldCoeff i .two) (matchCoeff i .two) (rowR₂ p)) ∧
    (∀ hE hF, RowPrimeCert (Fin 1) p hE hF (foldCoeff i .one) (matchCoeff i .one) (rowR₁ p))

theorem primeRows_to_middle {i : Fin 33} (hp : PrimeRows i) : MiddleRowCert i := by
  have rat₂ : (ratio i .two : ℝ) = rowR₂ (pieceStart i) := by
    unfold ratio rowR₂; push_cast; rfl
  have rat₁ : (ratio i .one : ℝ) = rowR₁ (pieceStart i) := by
    unfold ratio rowR₁; push_cast; rfl
  obtain ⟨_,_,_,hf₂,he₂,_⟩ := gates .two i
  obtain ⟨_,_,_,hf₁,he₁,_⟩ := gates .one i
  exact ⟨_, _, _, _, by exact_mod_cast hf₂, by exact_mod_cast he₂, by exact_mod_cast hf₁,
    by exact_mod_cast he₁, rat₂ ▸ row_gate i .two, rat₁ ▸ row_gate i .one, hp⟩

end Sarkozy.RecordInduction.MiddleRow
