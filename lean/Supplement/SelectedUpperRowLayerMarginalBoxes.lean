module

public import Supplement.SelectedUpperRowLayerMarginalSupports

/-! A uniform product of the six one-site allowed sets loses at most
495/p of its mass on restriction to injective rows, including after the
six exterior labels have been exposed. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Marginal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
  Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings
  Sarkozy.ExtractionK Sarkozy.Peyre
open LayerCycles (Y M)
open Exterior (Sign Pins unit error fixed augmented)
variable {p : ℕ} [Fact p.Prime]

theorem site_counts (hp : 10^14≤p) (W : WeilBound (ZMod p)) (B : Finset (ZMod p)) (hz : B.card≤12)
    (pin : Pins p) (hs : ∀ j v,pin j v=0 ∨ pin j v=1 ∨ pin j v= -1)
    (hm : ∀ j v,pin j v≠0→v∈B) {d : ℕ} (hc : ∀ j,pinCount pin j=d) (hd : d≤5) (j : Fin 6) :
    unit p d*(1-error p) ≤ ((pinAllowed B pin j).card:ℝ) ∧
    ((pinAllowed B pin j).card:ℝ) ≤ unit p d*(1+error p) := by
  refine ⟨?_,Exterior.allowed_upper hp W B pin hs hm j (hc j) hd⟩
  have H := pin_adm_card_ge W B pin hs hm d (fun i=>(hc i).le) ∅ (fun _=>0) j
  simp [hc] at H
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (Exterior.ePin_le hp hz hd) 1) (show 0≤unit p d by unfold unit;positivity)).trans (by simpa [unit] using H)

noncomputable def volume (A : Fin 6→Finset (ZMod p)) : ℝ := ∏ j, ((A j).card:ℝ)

theorem strict_fraction (A : Fin 6→Finset (ZMod p)) (hA : ∀ j,(A j).Nonempty) :
    let μ := FiniteLaw.pi fun j=>Coll.unifOn (A j) (hA j)
    prob μ Function.Injective * volume A = (Coll.strictSet A).card := by
  intro μ
  let Q := fun y : Flat p=>Function.Injective y
  have wt (y : Flat p) : μ.weight y*ind Q y =
      if y∈Coll.strictSet A then (volume A)⁻¹ else 0 := by
    rw [show μ.weight y=_ from Coll.product_allowed_weight A hA y]
    simp only [Coll.strictSet,mem_filter,mem_univ,true_and]
    by_cases z : Function.Injective y <;> by_cases a : ∀j,y j∈A j <;>
      simp [Q,z,a,ind,volume]
  have v : volume A≠0 := (prod_pos (fun i _=>by exact_mod_cast (hA i).card_pos)).ne'
  change (∑ y,μ.weight y*ind Q y)*volume A=_
  simp_rw [wt]
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_assoc,inv_mul_cancel₀ v,mul_one]

theorem fraction_bounds (A : Fin 6→Finset (ZMod p)) (hA : ∀ j,(p:ℝ)/33≤(A j).card) :
    (1-495/(p:ℝ))*volume A ≤ (Coll.strictSet A).card ∧
    ((Coll.strictSet A).card:ℝ) ≤ volume A := by
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have pos (i : Fin 6) : 0<((A i).card:ℝ) := (div_pos p0 (by norm_num)).trans_le (hA i)
  let w := fun i=>Coll.unifOn (A i) (card_pos.mp (by exact_mod_cast pos i))
  let lam := FiniteLaw.pi w
  have h := Cuts.prob_injective_ge w (κ:=33) (fun i t=>by
    change (if t∈A i then ((A i).card:ℝ)⁻¹ else 0)≤_
    rw [ZMod.card]
    split <;> first | positivity | (rw [←one_div,div_le_div_iff₀ (pos i) p0];linarith only [hA i]))
  have eq := strict_fraction A (fun i=>card_pos.mp (by exact_mod_cast pos i))
  change prob lam Function.Injective*volume A=_ at eq
  have n : (Fintype.card (Fin 6)).choose 2=15 := by decide
  rw [n,ZMod.card] at h
  change _ ≤ prob lam Function.Injective at h
  have v0 : 0≤volume A := prod_nonneg fun _ _=>Nat.cast_nonneg _
  rw [←eq]
  refine ⟨mul_le_mul_of_nonneg_right (by convert h using 1; ring) v0,?_⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (Cuts.prob_le_one' lam Function.Injective) v0

omit [Fact p.Prime] in
theorem minimum (hp : 10^14≤p) {d : ℕ} (hd : d≤5) :
    (p:ℝ)/33≤unit p d*(1-error p) := by
  have h : (2:ℝ)⁻¹^5≤(2:ℝ)⁻¹^d := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
  have r := RowFoldE.inv_sqrt_le hp
  have e : (32:ℝ)/33≤1-error p := by unfold error;linarith only [r]
  exact (by unfold unit; nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul h e (by norm_num)
    (by positivity)) (Nat.cast_nonneg (α:=ℝ) p)])

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Marginal
