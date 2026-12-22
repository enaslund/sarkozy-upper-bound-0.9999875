module

public import Supplement.SelectedMiddleCoherentLayerTriangleTransport
public import Sarkozy.Extraction.KernelAcyclic
public import Sarkozy.JointRows.CollBridge
public import Sarkozy.JointRows.Restrict

/-! Uniform matrix norm for a triangular character matching. Inactive cube
coordinates will be fixed on both sides before using this estimate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Extraction Sarkozy.Influence

variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev U (X : Type*) [Fintype X] [Nonempty X] := FiniteLaw.uniform X
noncomputable abbrev cube (p : ℕ) [Fact p.Prime] (I : Type*) [Fintype I] [DecidableEq I] := U (I→ZMod p)

/-- A bound for all real bilinear test functions, relative to the indicated
probability laws. -/
def Bound {X Y : Type*} [Fintype X] [Fintype Y] (μ : FiniteLaw X) (ν : FiniteLaw Y) (K : X→Y→ℝ) (c : ℝ) :=
  ∀ f g, |kernelForm μ ν K f g|≤c*nrm μ f*nrm ν g

theorem uniform_reindex {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (e : X≃Y) (f : Y→ℝ) : (U X).expect (fun x=>f (e x))=(U Y).expect f := by
  simp only [U,FiniteLaw.expect_uniform,e.sum_comp,Fintype.card_congr e]

theorem bound_reindex {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] (e : X≃A) (d : Y≃B) (K : A→B→ℝ) {c : ℝ}
    (h : Bound (U A) (U B) K c) : Bound (U X) (U Y) (fun x y=>K (e x) (d y)) c := by
  intro f g
  let F := fun a=>f (e.symm a)
  let G := fun b=>g (d.symm b)
  have k := h F G
  have ht a : (U B).expect (fun b=>K a b*G b)=(U Y).expect (fun y=>K a (d y)*g y) := by
    rw [←uniform_reindex d];simp [G]
  rw [kernelForm_apply] at k ⊢
  simp_rw [ht] at k
  rw [←uniform_reindex e] at k
  have n (e' : X≃A) (f' : X→ℝ) : nrm (U A) (fun a=>f' (e'.symm a))=nrm (U X) f' := by
    unfold nrm ip
    rw [←uniform_reindex e'];simp
  have nG : nrm (U B) G=nrm (U Y) g := by unfold nrm ip;rw [←uniform_reindex d];simp [G]
  rw [n e f,nG] at k
  simpa only [F,Equiv.symm_apply_apply] using k

theorem triangular_bound {k : ℕ} (hp : p≠2) (A : Finset (Fin k × Fin k)) (diag : ∀ i,(i,i)∈A)
    (tri : ∀ i j,(i,j)∈A → i≤j) :
    Bound (cube p (Fin k)) (cube p (Fin k)) (witnessKernel A (fun _ _=> (1:ZMod p))) ((Real.sqrt p)⁻¹^k) := by
  have ac : IsAcyclicWitness A := by
    intro i h
    have ord {a b : Fin k} (ab : Relation.TransGen (WitnessArc A) a b) : a<b := by
      induction ab with
      | single h => exact lt_of_le_of_ne (tri _ _ h.1) h.2
      | tail _ h ih => exact ih.trans (lt_of_le_of_ne (tri _ _ h.1) h.2)
    exact lt_irrefl i (ord h)
  let T := Fin k→ZMod p
  let K := witnessKernel A (fun _ _=> (1:ZMod p))
  have raw := witnessKernel_opBound hp diag (fun _ _=>Or.inl rfl) ac (ς:=fun _ _=> (1:ZMod p))
  have card : ((univ:Finset T).card:ℝ)=(p:ℝ)^k := by simp [T,ZMod.card]
  have pc : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have s : 0<Real.sqrt p := Real.sqrt_pos.mpr pc
  have eps : ((p:ℝ)^k)⁻¹ * (Real.sqrt p)^k = (Real.sqrt p)⁻¹^k := by
    rw [←inv_pow,←mul_pow]
    congr 1
    field_simp
    nlinarith only [Real.sq_sqrt pc.le]
  have normalized : OpBound univ univ (fun x y=>K x y / ((univ:Finset T).card:ℝ)) ((Real.sqrt p)⁻¹^k) := by
    rw [←eps]
    have h := raw.smul ((p:ℝ)^k)⁻¹
    rw [abs_of_nonneg (show 0≤((p:ℝ)^k)⁻¹ by positivity)] at h
    simpa only [card,div_eq_mul_inv,mul_comm (K _ _)] using h
  have H := JointRows.Coll.formBound_of_opBound (U T) univ (fun x=>by simp [U,FiniteLaw.uniform]) K
    (show 0≤(Real.sqrt p)⁻¹^k by positivity) normalized
  intro f g
  exact JointRows.Restrict.kf_eq_kernelForm (U T) K f g ▸ H f g

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
