module

public import Supplement.PhysicalUpperSoftNineTrace
public import Sarkozy.PositiveRoots.Layer
public import Sarkozy.SpectralD.StarMatrix

/-! On the translation-invariant mean-zero subspace, the complete soft
star form vanishes. This removes its order p⁻¹ᐟ² term from the contraction. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.SpectralD.StarMatrix Sarkozy.SpectralC Sarkozy.Labellings Sarkozy.PartV Sarkozy.Cuts
open Sarkozy.Recentering

variable {p : ℕ} [Fact p.Prime] {k : Fin 3}
variable (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty)

def ShiftInvariant (f : (I → ZMod p) → ℝ) : Prop := ∀ c : ZMod p,∀ x,f (fun i => x i+c)=f x

private theorem coord_orthogonal {f : (I → ZMod p) → ℝ} (hf : ShiftInvariant f)
    (h0 : (halfLaw hn).expect f=0) (i : I) (a : ZMod p → ℝ) :
    (halfLaw hn).expect (fun x => f x*a (x i))=0 := by
  let μ := halfLaw hn
  let u := FiniteLaw.uniform (ZMod p)
  have eq (c : ZMod p) : μ.expect (fun x => f x*a (x i+c))=μ.expect (fun x => f x*a (x i)) := by
    have d := graphLaw_expect_affine (halfGraph k) (chart_nonempty hn) (α:=1) (by simp) c (fun x => f x*a (x i))
    simpa only [one_mul,hf c] using d
  have avg (x : I → ZMod p) : u.expect (fun c => a (x i+c))=u.expect a := uniform_expect_equiv (Equiv.addLeft (x i)) a
  calc μ.expect (fun x => f x*a (x i)) = u.expect (fun c => μ.expect (fun x => f x*a (x i+c))) := by simp only [eq,FiniteLaw.expect_const]
       _ = μ.expect (fun x => u.expect (fun c => f x*a (x i+c))) := expect_comm _ _ _
       _ = 0 := by simp only [FiniteLaw.expect_const_mul,avg,FiniteLaw.expect_mul_const,show μ.expect f=0 from h0,zero_mul]

private theorem left_zero {f : (I → ZMod p) → ℝ} (hf : ShiftInvariant f) (h0 : (halfLaw hn).expect f=0)
    (g : (I → ZMod p) → ℝ) (i : I) (A : ZMod p → (I → ZMod p) → ℝ) :
    kernelForm (halfLaw hn) (halfLaw hn) (fun x y => A (x i) y) f g=0 := by
  rw [kernelForm_apply]
  exact coord_orthogonal hn hf h0 i (fun t => (halfLaw hn).expect (fun y => A t y*g y))

private theorem right_zero {g : (I → ZMod p) → ℝ} (hg : ShiftInvariant g) (h0 : (halfLaw hn).expect g=0)
    (f : (I → ZMod p) → ℝ) (j : I) (A : (I → ZMod p) → ZMod p → ℝ) :
    kernelForm (halfLaw hn) (halfLaw hn) (fun x y => A x (y j)) f g=0 := by
  rw [←kernelForm_transpose]
  exact left_zero hn hg h0 f j (fun t x => A x t)

private theorem form_sum {X ι : Type*} [Fintype X] (μ : FiniteLaw X) (S : Finset ι) (K : ι → X → X → ℝ) (f g : X → ℝ) :
    kernelForm μ μ (fun x y => ∑ i ∈ S,K i x y) f g=∑ i ∈ S,kernelForm μ μ (K i) f g := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [kernelForm_apply,FiniteLaw.expect]
  | @insert i S hi ih => simp only [sum_insert hi,PositiveRoots.Layer.kernelForm_add_kernel,ih]

theorem invariant_stars_zero (D : I → I → ℝ) {f g : (I → ZMod p) → ℝ}
    (hf : ShiftInvariant f) (hg : ShiftInvariant g) (hf0 : (halfLaw hn).expect f=0) (hg0 : (halfLaw hn).expect g=0) :
    kernelForm (halfLaw hn) (halfLaw hn) (softStarPart D) f g=0 := by
  unfold softStarPart starPart
  simp only [PositiveRoots.Layer.kernelForm_add_kernel,form_sum]
  have row (i : I) (A : ZMod p → (I → ZMod p) → ℝ) := left_zero hn hf hf0 g i A
  have col (j : I) (A : (I → ZMod p) → ZMod p → ℝ) := right_zero hn hg hg0 f j A
  have pairs : (∑ i,∑ j,kernelForm (halfLaw hn) (halfLaw hn) (fun x y => D i j*chiRe (y j-x i)) f g)=0 :=
    sum_eq_zero fun i _ => sum_eq_zero fun j _ => row i (fun t y => D i j*chiRe (y j-t))
  rw [pairs,zero_add,show (∑ i,∑ S ∈ supports I,kernelForm (halfLaw hn) (halfLaw hn)
    (fun x y => (∏ j ∈ S,D i j)*∏ j ∈ S,chiRe (y j-x i)) f g)=0 from
    sum_eq_zero fun i _ => sum_eq_zero fun S _ => row i (fun t y => (∏ j ∈ S,D i j)*∏ j ∈ S,chiRe (y j-t))]
  rw [zero_add]
  exact sum_eq_zero fun S _ => sum_eq_zero fun j _ => col j (fun x t => (∏ i ∈ S,D i j)*∏ i ∈ S,chiRe (t-x i))

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
