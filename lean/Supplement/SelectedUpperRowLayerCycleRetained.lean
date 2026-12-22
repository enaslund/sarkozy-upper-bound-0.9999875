module

public import Supplement.SelectedUpperRowLayerCycleLoss
public import Supplement.SelectedUpperRowThinSymmetric

/-! Restore all cross-parity exclusions and the physical normalizing
mass after tensorizing the two three-site cycle laws. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
open Finset Sarkozy.FiveType Sarkozy.JointRows Sarkozy.Labellings Sarkozy.Peyre
open ReservedFold.FoldProduct (mark)
variable {p : ℕ} [Fact p.Prime]

theorem flip {b x y : Y p} (h3 : p%4=3) (hb : Function.Injective (fun v : Fin 2×Fin 3=>b v.1 v.2)) :
    Admissible b x y ↔ Admissible b y x := by
  rw [split h3 _ _ _ hb,split h3 _ _ _ hb]
  constructor <;> rintro ⟨h,a,e,m₀,m₁⟩ <;> exact ⟨fun i=>part_swap.mp (h i),e,a,
    fun j k eq=>m₁ k j eq.symm,fun j k eq=>m₀ k j eq.symm⟩

open Classical in
theorem corr_of_parts (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (fun v : Fin 2×Fin 3=>b v.1 v.2)) (ν : FiniteLaw (Y p×Y p))
    (v : ℝ) (hv : ∀ z,ν.weight z=if Admissible b z.1 z.2 then v else 0)
    {c : ℝ} (hc : 0≤c)
    (H : ∀ (t : Fin 2) (h : (fibre b t).Nonempty),CorrLe (partLaw b t h) Prod.fst Prod.snd c) :
    let d := 540/(p:ℝ)
    CorrLe ν Prod.fst Prod.snd ((c+(d/(1-d))^2+d)/(1-d)) := by
  intro d
  obtain ⟨⟨x₀,y₀⟩,_,hz⟩ := exists_ne_zero_of_sum_ne_zero (ν.total.trans_ne one_ne_zero)
  have zA : Admissible b x₀ y₀ := by by_contra n;exact hz ((hv _).trans (ite_eq_right n))
  have v0 : 0<v := ((ν.nonneg _).lt_of_ne (Ne.symm hz)).trans_eq ((hv _).trans (ite_eq_left zA))
  have hn (t) : (fibre b t).Nonempty :=
    ⟨(x₀ t,y₀ t),mem_filter.mpr ⟨mem_univ _,((split h3 _ _ _ hb).mp zA).1 t⟩⟩
  let μ := base b hn
  let C := ∏t,((fibre b t).card:ℝ)⁻¹
  let Z := C/v
  have c0 : 0<C := prod_pos (fun t _=>inv_pos.mpr (by exact_mod_cast (hn t).card_pos))
  have scaled (x y : Y p) : Z*ν.weight (x,y)=μ.weight (x,y)*mark (Across x ∧ Across y ∧ Mixed x y) := by
    rw [hv,base_weight,split h3 b x y hb]
    simp only [mark]
    split_ifs <;> simp_all only [and_self,and_false,and_true,not_false_eq_true,mul_one,mul_zero]
    all_goals first | exact div_mul_cancel₀ _ v0.ne' | tauto
  have bounds (x y : Y p) : Z*ν.weight (x,y)≤μ.weight (x,y) := by rw [scaled];unfold mark;split <;> simp [μ.nonneg]
  have keep (x : Y p) (hx : Across x) : (1-d)*(Thin.left μ).weight x≤Z*(Thin.left ν).weight x := by
    by_cases blank : (Thin.left μ).weight x=0
    · rw [blank,mul_zero];exact mul_nonneg (div_nonneg c0.le v0.le) ((Thin.left ν).nonneg _)
    have rwgt : ∃ y,μ.weight (x,y)≠0 := by
      rw [Thin.left_weight] at blank
      obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero blank; exact ⟨y,hy⟩
    obtain ⟨y,hy⟩ := rwgt
    have valid : ∀t,Part b t (x t) (y t) := by by_contra n;exact hy ((base_weight b hn x y).trans (ite_eq_right n))
    let row := fun t=>(valid t).1
    let D := draw hp h3 W b x hb row
    let ok := fun w=>Across w ∧ Mixed x w
    have eq : Z*(Thin.left ν).weight x=(Thin.left μ).weight x*D.expect (fun w=>mark (ok w)) := by
      rw [Thin.left_weight,mul_sum,FiniteLaw.expect,mul_sum]
      apply sum_congr rfl;intro w _
      rw [scaled,base_given hp h3 W b x hb row hn w]
      simp only [hx,true_and,mul_assoc];rfl
    have total : D.expect (fun w=>mark (¬ok w))+D.expect (fun w=>mark (ok w))=1 := by
      rw [←FiniteLaw.expect_add,←D.expect_const 1];apply D.expect_congr;intro w
      by_cases q : ok w <;> simp [mark,q]
    have loss := draw_loss hp h3 W b x hb row
    change D.expect (fun w=>mark (¬ok w))≤d at loss
    rw [eq,mul_comm (1-d)]
    exact mul_le_mul_of_nonneg_left (by linarith only [loss,total]) ((Thin.left μ).nonneg _)
  apply Thin.corr_of_retained μ ν Across hc (div_pos c0 v0) (by dsimp [d];positivity)
    (by dsimp [d]; have hp' : (10:ℝ)^14≤p := by exact_mod_cast hp
        rw [div_lt_one (by linarith : (0:ℝ)<p)];linarith)
    (base_corr b hn hc (fun t=>H t _)) _ _ bounds _ keep
  · intro x y;rw [base_weight,base_weight]
    exact if_congr (forall_congr' (fun _=>part_swap)) rfl rfl
  · intro x y;rw [hv,hv];exact if_congr (flip h3 hb) rfl rfl
  · intro x y h;rw [hv];apply ite_eq_right
    intro full
    obtain ⟨_,a,c',_⟩ := (split h3 b x y hb).mp full;exact h ⟨a,c'⟩

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
