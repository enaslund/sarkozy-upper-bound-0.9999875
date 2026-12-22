module

public import Supplement.PhysicalUpperSoftNineTrace
public import Sarkozy.Peyre.Basic

/-! The two physical marginal integrals of every nine-site star kernel.
The degree-two trace is constant on the support of the graph law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.SpectralC Sarkozy.PartV Sarkozy.Labellings
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}
variable (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty)

private theorem reversed (hp3 : p%4=3) (S : Finset I) (y : I → ZMod p) (a : ZMod p) :
    (∏ j ∈ S,chiRe (y j-a))=(-1:ℝ)^S.card*traceFactor S y a := by
  have h (j : I) : chiRe (y j-a)= -chiRe (a-y j) := by
    calc chiRe (y j-a) = chiRe (-(a-y j)) := congrArg chiRe (by abel)
         _ = _ := chiRe_neg (by omega) hp3 _
  simp only [h,prod_neg,traceFactor]

private theorem single (hp2 : p≠2) (a : ZMod p) :
    (FiniteLaw.uniform (ZMod p)).expect (fun t => chiRe (t-a))=0 := by
  have he (t : ZMod p) : traceFactor ({0}:Finset I) (fun _ => a) t=chiRe (t-a) := by simp [traceFactor]
  exact (((FiniteLaw.uniform (ZMod p)).expect_congr he).symm.trans
    (trace_uniform ({0} : Finset I) (fun _ => a))).trans (starMean_singleton hp2 0 (fun _ => a))

noncomputable def rowTrace (D : I → I → ℝ) (f : Finset I → ℝ) : ℝ :=
  ∑ i,∑ S ∈ supports I,(∏ j ∈ S,D i j)*f S

noncomputable def colTrace (D : I → I → ℝ) (f : Finset I → ℝ) : ℝ :=
  ∑ S ∈ supports I,∑ j,(∏ i ∈ S,D i j)*f S

noncomputable def reversedMean (S : Finset I) (x : I → ZMod p) : ℝ :=
  (-1:ℝ)^S.card*starMean S x

theorem marginal_left (hp3 : p%4=3) (D : I → I → ℝ) (x : I → ZMod p) :
    (halfLaw hn).expect (fun y => softStarPart D x y)=
      rowTrace D (fun S => (halfLaw hn).expect (reversedMean S)) + colTrace D (fun S => starMean S x) := by
  have hp2 : p≠2 := by omega
  have h₁ (i j : I) : (halfLaw hn).expect (fun y => chiRe (y j-x i))=0 :=
    (coordinate_uniform hn j (fun t => chiRe (t-x i))).trans (single hp2 _)
  have h₂ (i : I) (S : Finset I) : (halfLaw hn).expect (fun y => ∏ j ∈ S,chiRe (y j-x i))=
      (halfLaw hn).expect (reversedMean S) := by
    change _ = (halfLaw hn).expect (fun y => (-1:ℝ)^S.card*starMean S y)
    simp only [reversed hp3,FiniteLaw.expect_const_mul,trace_average hn]
  have h₃ (j : I) (S : Finset I) : (halfLaw hn).expect (fun y => ∏ i ∈ S,chiRe (y j-x i))=
      starMean S x := (coordinate_uniform hn j (traceFactor S x)).trans (trace_uniform S x)
  simp only [softStarPart,starPart,FiniteLaw.expect_add,FiniteLaw.expect_sum,FiniteLaw.expect_const_mul,
    h₁,h₂,h₃,mul_zero,sum_const_zero,zero_add,rowTrace,colTrace]

theorem marginal_right (hp3 : p%4=3) (D : I → I → ℝ) (y : I → ZMod p) :
    (halfLaw hn).expect (fun x => softStarPart D x y)=
      rowTrace D (fun S => reversedMean S y) + colTrace D (fun S => (halfLaw hn).expect (starMean S)) := by
  have hp2 : p≠2 := by omega
  have h₁ (i j : I) : (halfLaw hn).expect (fun x => chiRe (y j-x i))=0 := by
    have e (t : ZMod p) : chiRe (y j-t)=(-1:ℝ)*chiRe (t-y j) := by
      calc chiRe (y j-t) = chiRe (-(t-y j)) := congrArg chiRe (by abel)
           _ = -chiRe (t-y j) := chiRe_neg hp2 hp3 _
           _ = _ := (neg_one_mul _).symm
    simp only [e,FiniteLaw.expect_const_mul,coordinate_uniform hn i (fun t => chiRe (t-y j)),single hp2,mul_zero]
  have h₂ (i : I) (S : Finset I) : (halfLaw hn).expect (fun x => ∏ j ∈ S,chiRe (y j-x i))=
      reversedMean S y := by
    simp only [reversed hp3,FiniteLaw.expect_const_mul,coordinate_uniform hn i (traceFactor S y),trace_uniform,reversedMean]
  have h₃ (j : I) (S : Finset I) : (halfLaw hn).expect (fun x => ∏ i ∈ S,chiRe (y j-x i))=
      (halfLaw hn).expect (starMean S) := trace_average hn S (y j)
  simp only [softStarPart,starPart,FiniteLaw.expect_add,FiniteLaw.expect_sum,FiniteLaw.expect_const_mul,
    h₁,h₂,h₃,mul_zero,sum_const_zero,zero_add,rowTrace,colTrace]

theorem star_mass (hp3 : p%4=3) (D : I → I → ℝ) :
    (halfLaw hn).expect (fun x => (halfLaw hn).expect (fun y => softStarPart D x y)) =
    rowTrace D (fun S => (halfLaw hn).expect (reversedMean S)) +
    colTrace D (fun S => (halfLaw hn).expect (starMean S)) := by
  simp only [marginal_left hn hp3,FiniteLaw.expect_add,FiniteLaw.expect_const,colTrace,
    FiniteLaw.expect_sum,FiniteLaw.expect_const_mul]

theorem degree_two_on_support (hp2 : p≠2) (S : Finset I) (hs : S.card=2)
    (x : I → ZMod p) (hx : (halfLaw hn).weight x≠0) : starMean S x = -(p:ℝ)⁻¹ := by
  obtain ⟨i,j,hij,rfl⟩ := exists_pair_of_card_two hs
  obtain ⟨_,_,_,inj⟩ := graphWeight_hyps (halfGraph k) (chart_nonempty hn)
  exact starMean_pair hp2 x (inj x i j hx hij)

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
