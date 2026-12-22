module

public import Supplement.SelectedUpperRowReservedFoldRates
public import Supplement.SelectedUpperRowReservedFoldEdge

/-! Restrictions of the strict Paley edge to the two one-pin supports. -/
@[expose] public section
open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold
open Finset Sarkozy.Peyre Sarkozy.JointRows Sarkozy.NormBoundsPaper Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem ratio {n : ℝ} (hp : 10^14≤p) (hn : (p:ℝ)/4-5≤n) (hn' : n≤p/4+1) :
    (1/2-12/(p:ℝ))*(p:ℝ)⁻¹ ≤ (2/((p:ℝ)*((p:ℝ)-1)))*n ∧
    (2/((p:ℝ)*((p:ℝ)-1)))*n ≤ (1/2-12/(p:ℝ)+16/(p:ℝ))*(p:ℝ)⁻¹ := by
  have h : (10:ℝ)^14≤p := by exact_mod_cast hp
  have hp0 : (0:ℝ)<p := by linarith
  have hp1 : (0:ℝ)<p-1 := by linarith
  constructor <;> field_simp <;> nlinarith only [mul_le_mul_of_nonneg_left hn hp0.le,
    mul_le_mul_of_nonneg_left hn' hp0.le,h]

theorem pair_corr (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) :
    CorrLe (pairLaw hp h3 W b) Prod.fst Prod.snd (2*(√(p:ℝ))⁻¹+(1/100)*(√(p:ℝ))⁻¹^2) := by
  let ν := pairLaw hp h3 W b
  let μ := wholeEdge h3
  let q := 2/((p:ℝ)*((p:ℝ)-1))
  let Z := ((pairs b).card:ℝ)*q
  let t := 1/2-12/(p:ℝ)
  let d := 16/(p:ℝ)
  let A := source b
  let B := sink b
  have hP : (10:ℝ)^14≤p := by exact_mod_cast hp
  have hM : 0<((pairs b).card:ℝ) := by exact_mod_cast (pairs_nonempty hp h3 W b).card_pos
  have hq : 0<q := div_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  have ht : 0<t := by dsimp only [t]; rw [sub_pos,div_lt_iff₀ (by linarith : (0:ℝ)<p)]; linarith
  have scaled (x y) : Z*ν.weight (x,y) = if x∈A ∧ y∈B then μ.weight (x,y) else 0 := by
    simp only [ν,μ,whole_weight,pair_weight,A,B,Z]
    by_cases hx : x∈source b <;> by_cases hy : y∈sink b <;> by_cases he : edge x y
      <;> simp only [hx,hy,he,and_true,and_false,ite_true,ite_false,mul_zero]
    dsimp only [q]
    field_simp [hM.ne']

  have zero (x y) : Thin.removed μ ν Z (·∈A) (·∈B) x y=0 := by
    dsimp only [Thin.removed]
    rw [scaled]; split <;> simp_all
  have hh := Thin.corr μ ν (·∈A) (·∈B) (show 0≤rho p from Real.sqrt_nonneg _) (le_refl (0:ℝ))
    (show 0<Z from mul_pos hM hq) ht (show 0≤d from by dsimp only [d]; positivity) (whole_corr h3)
    (fun x y=>by rw [scaled]; split <;> first | exact le_rfl | exact μ.nonneg _)
    (fun x y h=>by rw [show ν.weight (x,y)=_ from pair_weight hp h3 W b x y];
                   exact ite_eq_right (fun hh=>h ⟨hh.1,hh.2.1⟩))
    (fun x hx=>by
      rw [show (Thin.left μ).weight x=_ from whole_left h3 x,
        show (Thin.left ν).weight x=_ from pair_left hp h3 W b x,ite_eq_left hx]
      have eq : Z*(((forward b x).card:ℝ)*((pairs b).card:ℝ)⁻¹)=q*((forward b x).card:ℝ) := by
        dsimp only [Z]; field_simp
      rw [eq]
      exact ratio hp (forward_card W b x hx).1 (forward_card W b x hx).2)
    (fun y hy=>by
      rw [show (Thin.right μ).weight y=_ from whole_right h3 y,
        show (Thin.right ν).weight y=_ from pair_right hp h3 W b y,ite_eq_left hy]
      have eq : Z*(((backward b y).card:ℝ)*((pairs b).card:ℝ)⁻¹)=q*((backward b y).card:ℝ) := by
        dsimp only [Z]; field_simp
      rw [eq]
      exact ratio hp (backward_card h3 W b y hy).1 (backward_card h3 W b y hy).2)
    (fun x=>by simp only [zero,sum_const_zero,zero_mul,le_refl])
    (fun y=>by simp only [zero,sum_const_zero,zero_mul,le_refl])
  intro f g hf hg
  exact (hh f g hf hg).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (unary_rate hp)
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold
