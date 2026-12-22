module

public import Supplement.SelectedOrdinaryColumnStrands
public import Supplement.SelectedOrdinaryColumnPrices
public import Supplement.SelectedOrdinarySingleMoments

/-! Rank-sensitive conditional moments of a single column on the genuine strict pin fibres. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
open Finset Sarkozy.Labellings Sarkozy.Target Sarkozy.SecondOrder Sarkozy.ExtractionK Marginal
variable {p : ℕ} [Fact p.Prime]
variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil) (hM : Target.MovingRoot)
  {b : Flat p} (hb : Function.Injective b)
include hp h3 W hW hM hb
set_option maxHeartbeats 1500000 in
theorem fibre_moments (d : Bool×I) (x : Flat p) (i : I) {v : ZMod p} (good : Function.update x i v∈S b) :
    let Φ := fibre b x i
    let r := 1/√(p:ℝ)
    ((1/(Φ.card:ℝ))*∑z∈Φ,strand d b (Function.update x i z) i^2 ≤ r^2*((21/10)*L d i)) ∧
    |(1/(Φ.card:ℝ))*∑z∈Φ,strand d b (Function.update x i z) i|≤(1300*L d i)*r^2 := by
  classical
  intro Φ r
  have odd : p≠2 := by omega
  let R := fun T : Marginal.group i=>roots b x i T.val
  let a := fun T : Marginal.group i=>(coeff d T.val:ℝ)
  let γ := (p:ℝ)/16/Φ.card
  have N : ∀T : Marginal.group i,2≤(R T).card ∧ (R T).card≤9 := by
    intro T
    have eq : (R T).card=T.val.card-1 := roots_card hb good T.property
    have z := active_card (mem_filter.mp T.property).1
    omega
  have f := fibre_formula hb x i
  have F := Single.fibre_floor hp W hb x i
  have g1 : γ≤100001/100000 := F.2
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10^7 := by simpa only [r,one_div] using Base.rate hp
  have low := (fun T : Marginal.group i=>(N T).1)
  have pc := fibre_second_moment (p:=p) (κ:=Fin 4) (ι:=Marginal.group i) hM odd (Trace.root hb i)
    (Trace.root_inj hb i) (fun k=>(Trace.orient hb i k:ZMod p)) (excluded b x i)
    R (roots_inj hb good) low a Φ (by
      ext z : 1
      rw [show Φ=_ from f]
      simp only [mem_filter]) F.1
  rw [Fintype.card_fin] at pc
  rw [show (p:ℝ)/(2:ℝ)^4/Φ.card=γ by dsimp only [γ];norm_num] at pc
  have nz (k : Fin 4) : (Trace.orient hb i k:ZMod p)≠0 := pin_char_cast_ne_zero (pin_pm hb i (Trace.enum hb i k))
  have inE (k : Fin 4) : Trace.root hb i k∈excluded b x i := mem_union_left _ (Trace.root_mem hb i k)
  have fc := fibre_first_moment (p:=p) (κ:=Fin 4) (ι:=Marginal.group i) hW hM odd (Trace.root hb i) (Trace.root_inj hb i)
    (fun k=>(Trace.orient hb i k:ZMod p)) nz (excluded b x i) inE R low a Φ (by
      ext z : 1
      rw [show Φ=_ from f]
      simp only [mem_filter]) F.1
  rw [Fintype.card_fin] at fc
  rw [show (p:ℝ)/(2:ℝ)^4/Φ.card=γ by dsimp only [γ];norm_num] at fc
  have l : (∑T,|a T|)=L d i := local_l d i
  simp only [strand_at]
  constructor
  · exact pc.trans (second_price a (fun T=>(R T).card) N r0 r1 g1 (local_a d i) l (site d i))
  · have fprice := Single.first_price a (fun T=>(R T).card) N r0 r1 g1 (excluded_card b x i)
    change _≤(1300*(∑T,|a T|))*r^2 at fprice
    rw [l] at fprice
    exact fc.trans fprice

theorem weighted_fibre_moments (d : Bool×I) (x : Flat p) (i : I) :
    let μ := Base.law hp W hb
    let r := 1/√(p:ℝ)
    (∑z,μ.weight (Function.update x i z)*strand d b (Function.update x i z) i^2 ≤
      (r^2*((21/10)*L d i))*∑z,μ.weight (Function.update x i z)) ∧
    |∑z,μ.weight (Function.update x i z)*strand d b (Function.update x i z) i|≤
      ((1300*L d i)*r^2)*∑z,μ.weight (Function.update x i z) := by
  classical
  intro μ r
  by_cases h : ∃z,Function.update x i z∈S b
  · obtain ⟨v,good⟩:=h
    let Φ := fibre b x i
    let c := ((S b).card:ℝ)⁻¹
    let F := fun z=>strand d b (Function.update x i z) i
    have c0 : 0≤c := by dsimp only [c];positivity
    have n : (0:ℝ)<Φ.card := Nat.cast_pos.mpr (Single.fibre_floor hp W hb x i).1.card_pos
    have mass := Single.fibre_sum hp W hb x i good (fun _=>1)
    simp only [mul_one,sum_const,nsmul_eq_mul] at mass
    change (∑z,μ.weight (Function.update x i z))=c*(Φ.card:ℝ) at mass
    obtain ⟨sq,mean⟩ := fibre_moments hp h3 W hW hM hb d x i good
    rw [Single.fibre_sum hp W hb x i good (fun z=>F z^2),Single.fibre_sum hp W hb x i good F,mass]
    change (c*∑z∈Φ,F z^2≤r^2*((21/10)*L d i)*(c*Φ.card)) ∧ |c*∑z∈Φ,F z|≤((1300*L d i)*r^2)*(c*Φ.card)
    change (1/(Φ.card:ℝ))*(∑z∈Φ,F z^2)≤r^2*((21/10)*L d i) at sq
    change |(1/(Φ.card:ℝ))*(∑z∈Φ,F z)|≤(1300*L d i)*r^2 at mean
    rw [one_div_mul_eq_div,div_le_iff₀ n] at sq
    rw [one_div_mul_eq_div,abs_div,abs_of_pos n,div_le_iff₀ n] at mean
    rw [abs_mul,abs_of_nonneg c0]
    exact ⟨(mul_le_mul_of_nonneg_left sq c0).trans_eq (by ring),(mul_le_mul_of_nonneg_left mean c0).trans_eq (by ring)⟩
  · have z (t : ZMod p) : μ.weight (Function.update x i t)=0 := by
      change (if Function.update x i t∈S b then _ else 0)=0
      exact ite_eq_right (fun e=>h ⟨t,e⟩)
    simp only [z,zero_mul,sum_const_zero,mul_zero,abs_zero,le_refl,and_self]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
