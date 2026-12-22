module

public import Supplement.SelectedUpperRowLayerFoldRowMass
public import Sarkozy.JointRows.ChartBound

/-! Normalize and recenter the reserved fold on its strict pin law. Both
directions of the marginal are counted, including the transposed cross signs. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.ExtractionK
  Sarkozy.JointRows Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
open LayerCycles (Y)
variable {p : ℕ} [Fact p.Prime]

theorem compatible_swap (s : Exterior.Sign) (x y : Flat p) :
    Coll.Compatible (pinSwap s) y x ↔ Coll.Compatible s x y := by
  constructor
  · rintro ⟨dis,sgn⟩
    refine ⟨fun i j h=>dis j i h.symm,?_⟩
    rintro ⟨i,j⟩ he
    have m : (j,i)∈Coll.pairSet (pinSwap s) := mem_filter.mpr ⟨mem_univ _,neg_ne_zero.mpr (mem_filter.mp he).2⟩
    have H := sgn (j,i) m
    change quadraticChar (ZMod p) ((-(s i j):ℤ)*(x i-y j))=1 at H
    have eq : ((-(s i j):ℤ):ZMod p)*(x i-y j)=(s i j:ZMod p)*(y j-x i) := by push_cast;ring
    rwa [eq] at H
  · rintro ⟨dis,sgn⟩
    refine ⟨fun i j h=>dis j i h.symm,?_⟩
    rintro ⟨i,j⟩ he
    have m : (j,i)∈Coll.pairSet s := mem_filter.mpr ⟨mem_univ _,fun h=>(mem_filter.mp he).2 (by simp [pinSwap,h])⟩
    have H := sgn (j,i) m
    change quadraticChar (ZMod p) ((-(s j i):ℤ)*(x j-y i))=1
    have eq : ((-(s j i):ℤ):ZMod p)*(x j-y i)=(s j i:ZMod p)*(y i-x j) := by push_cast;ring
    rwa [eq]

private theorem shape : (Coll.pairSet sign).card=18 ∧ (Coll.pairSet (pinSwap sign)).card=18 ∧
    (∀ j,(pinNY sign j).card=3) ∧ ∀ j,(pinNY (pinSwap sign) j).card=3 := by decide +kernel

theorem raw_swap (x y : Flat p) : Coll.rawKer (pinSwap sign) y x = Coll.rawKer sign x y := by
  have s : ∀ i j,sign i j=0 ∨ sign i j=1 ∨ sign i j= -1 := by decide +kernel
  rw [Coll.rawKer_indicator _ (pinSwap_signs s),Coll.rawKer_indicator _ s,shape.1,shape.2.1]
  by_cases h : Coll.Compatible sign x y
  · rw [ite_eq_left h,ite_eq_left ((compatible_swap _ _ _).mpr h)]
  · rw [ite_eq_right h,ite_eq_right (fun hy=>h ((compatible_swap _ _ _).mp hy))]

variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (fun i : I=>b i.1 i.2))

theorem first_moments :
    let μ := flatRef hp h3 W b hb
    let K := Coll.rawKer (F:=ZMod p) sign
    let d := 1500*(√(p:ℝ))⁻¹
    |RowsA.mass μ K-1|≤d ∧ nrm μ (cen μ (kone μ K))≤d ∧ nrm μ (cen μ (kone' μ K))≤d := by
  intro μ K d
  have signs : ∀ i j,sign i j=0 ∨ sign i j=1 ∨ sign i j= -1 := by decide +kernel
  have L := nrm_le_of_abs_le μ (fun x=>kone μ K x-1) (show 0≤d by positivity)
    (row_mass hp h3 W b hb sign signs (by decide : 3≤3) shape.1 shape.2.2.1)
  have R := nrm_le_of_abs_le μ (fun x=>kone' μ K x-1) (show 0≤d by positivity) (fun x hx=>by
    have eq : kone' μ K x = kone μ (Coll.rawKer (pinSwap sign)) x :=
      sum_congr rfl fun y _=>congrArg (μ.weight y * ·) (raw_swap y x).symm
    rw [eq]
    exact row_mass hp h3 W b hb (pinSwap sign) (pinSwap_signs signs) (by decide : 3≤3)
      shape.2.1 shape.2.2.2 x hx)
  have center (f : Flat p→ℝ) : nrm μ (cen μ f) ≤ nrm μ (fun x=>f x-1) := by
    have eq : cen μ f=cen μ (fun x=>f x-1) := by funext x; simp only [cen,FiniteLaw.expect_sub,FiniteLaw.expect_const]; ring
    rw [eq]; exact RowsA.nrm_cen_le _ _
  refine ⟨?_,(center _).trans L,(center _).trans R⟩
  rw [RowsA.mass,kf_one_one,←μ.expect_const 1,←FiniteLaw.expect_sub]
  exact (Cuts.abs_expect_le_nrm μ _).trans L

theorem normalized (h4 : Sarkozy.Extraction.FourCycleBound p) :
    let μ := flatRef hp h3 W b hb
    FormBound μ (RowsA.chartKernel μ (Coll.rawKer sign)) ((83/5)*(√(p:ℝ))⁻¹) := by
  let μ := flatRef hp h3 W b hb
  let K := Coll.rawKer (F:=ZMod p) sign
  let r := (√(p:ℝ))⁻¹
  let d := 1500*r
  have hr : 0≤r := by positivity
  have rsmall : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have d0 : 0≤d := by positivity
  have dsmall : d≤1/1000 := by dsimp only [d];linarith
  obtain ⟨mass, left, right⟩ := first_moments hp h3 W b hb
  change |RowsA.mass μ K-1|≤d at mass
  have Z : 999/1000≤RowsA.mass μ K := by linarith only [(abs_le.mp mass).1,dsmall]
  have Z0 : 0<RowsA.mass μ K := by linarith
  have div : d/(1-d) ≤ 1502*r := by
    rw [div_le_iff₀ (by linarith : 0<1-d)]
    dsimp only [d] at *
    nlinarith only [mul_le_mul_of_nonneg_right rsmall hr,hr]
  have L := (RowsA.nrm_dens1_sub_one μ K mass (by linarith) left).trans div
  have R := (RowsA.nrm_dens2_sub_one μ K mass (by linarith) right).trans div
  change FormBound μ (RowsA.chartKernel μ K) (83/5*r)
  intro f g
  have nf := FiveType.nrm_nonneg μ f
  have ng := FiveType.nrm_nonneg μ g
  have A := raw hp h3 W b hb h4 (cen μ f) (cen μ g) (expect_cen ..) (expect_cen ..)
  have B := mul_le_mul (mul_le_mul_of_nonneg_left (RowsA.nrm_cen_le μ f) (show 0≤1631/100*r by positivity))
    (RowsA.nrm_cen_le μ g) (FiveType.nrm_nonneg _ _) (mul_nonneg (by positivity) nf)
  have per : |kf μ K (cen μ f) (cen μ g)|/RowsA.mass μ K ≤ (1633/100*r)*nrm μ f*nrm μ g := by
    rw [div_le_iff₀ Z0]
    have A' := A.trans B
    have U := mul_le_mul_of_nonneg_left Z (show 0≤(1633/100*r)*nrm μ f*nrm μ g by positivity)
    have h := mul_nonneg hr (mul_nonneg nf ng)
    linarith only [A',U,h]
  have l := (abs_ip_le μ f _).trans (mul_le_mul_of_nonneg_left L nf)
  have r' := (abs_ip_le μ _ g).trans (mul_le_mul_of_nonneg_right R ng)
  rw [RowsA.chart_centring μ K Z0.ne']
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_pos Z0,abs_mul]
  apply (add_le_add per (mul_le_mul l r' (abs_nonneg _) (mul_nonneg nf (by positivity)))).trans
  have rb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rsmall hr) nf) ng
  have hp0 := mul_nonneg hr (mul_nonneg nf ng)
  change _ ≤ (83/5*r)*nrm μ f*nrm μ g
  linarith only [rb,hp0]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
