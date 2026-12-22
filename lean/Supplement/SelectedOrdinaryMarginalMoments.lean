module

public import Supplement.SelectedOrdinaryMarginalStrands
public import Supplement.SelectedOrdinaryMarginalFibres
public import Supplement.SelectedOrdinaryMarginalRankPrices

public import Supplement.SelectedOrdinaryMarginalPrime

/-! The computed signed pivot coefficients pay the first and second moments on each strict exterior fibre. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
open Finset Sarkozy.Labellings Sarkozy.Target Sarkozy.SecondOrder Sarkozy.ExtractionK
variable {p : ℕ} [Fact p.Prime]
variable (hp : floor≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil) (hM : Target.MovingRoot)
  {b : Flat p} (hb : Function.Injective b)

include hp h3 W hW hM hb

set_option maxHeartbeats 1500000 in
theorem fibre_moments (x : Flat p) (i : I) {v : ZMod p} (good : Function.update x i v∈S b) :
    let Φ := fibre b x i
    let r := 1/√(p:ℝ)
    ((1/(Φ.card:ℝ))*∑z∈Φ,strand b (Function.update x i z) i^2 ≤ r^2*((1000071/1000000)*(squarePrice i:ℝ))) ∧
    |(1/(Φ.card:ℝ))*∑z∈Φ,strand b (Function.update x i z) i|≤5000000*r^2 := by
  classical
  intro Φ r
  have odd : p≠2 := by omega
  let R := fun T : group i=>roots b x i T.val
  let a := fun T : group i=>(weight T.val:ℝ)
  let γ := (p:ℝ)/16/Φ.card
  have N : ∀T : group i,2≤(R T).card ∧ (R T).card≤9 := by
    intro T
    have eq : (R T).card=T.val.card-1 := roots_card hb good T.property
    have z := active_card (mem_filter.mp T.property).1
    omega
  have f := fibre_formula hb x i
  have F := fibre_size hp W hb x i
  have g1 : γ≤1000000001/1000000000 := F.2
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10^12 := by simpa only [r,one_div] using floor_rate hp
  have low := (fun T : group i=>(N T).1)
  have pc := fibre_second_moment (p:=p) (κ:=Fin 4) (ι:=group i) hM odd (Trace.root hb i)
    (Trace.root_inj hb i) (fun k=>(Trace.orient hb i k:ZMod p)) (excluded b x i)
    R (roots_inj hb good) low a Φ (by
      ext z : 1
      rw [show Φ=_ from f]
      simp only [mem_filter]) F.1
  rw [Fintype.card_fin] at pc
  rw [show (p:ℝ)/(2:ℝ)^4/Φ.card=γ by dsimp only [γ];norm_num] at pc
  have nz (k : Fin 4) : (Trace.orient hb i k:ZMod p)≠0 := pin_char_cast_ne_zero (pin_pm hb i (Trace.enum hb i k))
  have inE (k : Fin 4) : Trace.root hb i k∈excluded b x i := mem_union_left _ (Trace.root_mem hb i k)
  have fc := fibre_first_moment (p:=p) (κ:=Fin 4) (ι:=group i) hW hM odd (Trace.root hb i) (Trace.root_inj hb i)
    (fun k=>(Trace.orient hb i k:ZMod p)) nz (excluded b x i) inE R low a Φ (by
      ext z : 1
      rw [show Φ=_ from f]
      simp only [mem_filter]) F.1
  rw [Fintype.card_fin] at fc
  rw [show (p:ℝ)/(2:ℝ)^4/Φ.card=γ by dsimp only [γ];norm_num] at fc
  have q0 : (0:ℝ)≤(squarePrice i:ℝ) := by rw [←square_mass];exact sum_nonneg fun _ _=>sq_nonneg _
  have lc : pivL a≤3584 := by
    change (∑T : group i,|(weight T.val:ℝ)|)≤3584
    rw [sum_coe_sort (group i) (fun T=>|(weight T:ℝ)|)]
    exact_mod_cast pivot_l1 i
  simp only [strand_at]
  constructor
  · exact pc.trans (rank_second a (fun T=>(R T).card) N r0 r1 g1 q0 (square_mass i) (linear_le_square i) lc)
  · exact fc.trans (rank_first a (fun T=>(R T).card) N r0 r1 g1 lc (excluded_card b x i))

theorem weighted_fibre_moments (x : Flat p) (i : I) :
    let μ := Base.law (floor_low hp) W hb
    let r := 1/√(p:ℝ)
    (∑z,μ.weight (Function.update x i z)*strand b (Function.update x i z) i^2 ≤
      (r^2*((1000071/1000000)*(squarePrice i:ℝ)))*∑z,μ.weight (Function.update x i z)) ∧
    |∑z,μ.weight (Function.update x i z)*strand b (Function.update x i z) i|≤
      (5000000*r^2)*∑z,μ.weight (Function.update x i z) := by
  classical
  intro μ r
  by_cases h : ∃z,Function.update x i z∈S b
  · obtain ⟨v,good⟩:=h
    let Φ := fibre b x i
    let c := ((S b).card:ℝ)⁻¹
    let F := fun z=>strand b (Function.update x i z) i
    have c0 : 0≤c := by dsimp only [c];positivity
    have n : (0:ℝ)<Φ.card := Nat.cast_pos.mpr (fibre_size hp W hb x i).1.card_pos
    have mass := fibre_sum hp W hb x i good (fun _=>1)
    simp only [mul_one,sum_const,nsmul_eq_mul] at mass
    change (∑z,μ.weight (Function.update x i z))=c*(Φ.card:ℝ) at mass
    obtain ⟨sq,mean⟩ := fibre_moments hp h3 W hW hM hb x i good
    rw [fibre_sum hp W hb x i good (fun z=>F z^2),fibre_sum hp W hb x i good F,mass]
    change (c*∑z∈Φ,F z^2≤r^2*((1000071/1000000)*(squarePrice i:ℝ))*(c*Φ.card)) ∧ |c*∑z∈Φ,F z|≤(5000000*r^2)*(c*Φ.card)
    change (1/(Φ.card:ℝ))*(∑z∈Φ,F z^2)≤r^2*((1000071/1000000)*(squarePrice i:ℝ)) at sq
    change |(1/(Φ.card:ℝ))*(∑z∈Φ,F z)|≤5000000*r^2 at mean
    rw [one_div_mul_eq_div,div_le_iff₀ n] at sq
    rw [one_div_mul_eq_div,abs_div,abs_of_pos n,div_le_iff₀ n] at mean
    rw [abs_mul,abs_of_nonneg c0]
    exact ⟨(mul_le_mul_of_nonneg_left sq c0).trans_eq (by ring),(mul_le_mul_of_nonneg_left mean c0).trans_eq (by ring)⟩
  · have z (t : ZMod p) : μ.weight (Function.update x i t)=0 := by
      change (if Function.update x i t∈S b then _ else 0)=0
      exact ite_eq_right (fun e=>h ⟨t,e⟩)
    simp only [z,zero_mul,sum_const_zero,mul_zero,abs_zero,le_refl,and_self]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
