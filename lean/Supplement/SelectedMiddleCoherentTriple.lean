module

public import Supplement.SelectedMiddleCoherentRankFactor

/-! Tensor estimates with one score label shared between the core and
private transforms. Taking the two-coordinate transform first retains
the gain of the free core or private coordinate, uniformly over the other. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots

section Abstract
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
abbrev Triple (Z : Type*) := Z×Z×Z
noncomputable def tripleLaw (π : FiniteLaw Z) := π.product (π.product π)
def flip (q : Triple Z) : Triple Z := (q.1,q.2.2,q.2.1)

theorem flip_norm (π : FiniteLaw Z) (F : Triple Z→ℝ) :
    nrm (tripleLaw π) (fun q => F (flip q))=nrm (tripleLaw π) F := by
  apply (sq_eq_sq₀ (nrm_nonneg _ _) (nrm_nonneg _ _)).mp
  simp only [nrm_sq_expect,tripleLaw,FiniteLaw.expect_product,flip]
  exact π.expect_congr (fun z => expect_comm π π _)

noncomputable def withArm (A : X→Z×Z→ℝ) (v P : Y→Z→ℝ) (x : X×Y) (q : Triple Z) :=
  A x.1 (q.1,q.2.1)*(v x.2 q.1*P x.2 q.2.2)

noncomputable def triple (u : X→Z→ℝ) (v : Y→Z→ℝ) (L : X→Z→ℝ) (P : Y→Z→ℝ)
    (x : X×Y) (q : Triple Z) := withArm (fun C q => u C q.1*L C q.2) v P x q

theorem withArm_norm (α : FiniteLaw X) (β : FiniteLaw Y) (π : FiniteLaw Z)
    (A : X→Z×Z→ℝ) (v P : Y→Z→ℝ) (hv : ∀ y z, |v y z| ≤ 1) {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hA : ∀ F,nrm α (recOp (π.product π) A F) ≤ a*nrm (π.product π) F)
    (hP : ∀ F,nrm β (recOp π P F) ≤ b*nrm π F) (F : Triple Z→ℝ) :
    nrm (α.product β) (recOp (tripleLaw π) (withArm A v P) F) ≤ (a*b)*nrm (tripleLaw π) F := by
  let γ := π.product π
  let G := fun y (q : Z×Z) => v y q.1*recOp π P (fun t => F (q.1,q.2,t)) y
  have eq (x : X×Y) : recOp (tripleLaw π) (withArm A v P) F x=recOp γ A (G x.2) x.1 := by
    simp only [recOp,withArm,tripleLaw,γ,G,FiniteLaw.expect_product,←FiniteLaw.expect_const_mul]
    apply π.expect_congr; intro z; apply π.expect_congr; intro s; apply π.expect_congr; intro t; ring
  apply nrm_le_of_sq_le _ _ (mul_nonneg ha hb)
  simp only [nrm_sq_expect]
  simp_rw [eq]
  simp only [FiniteLaw.expect_product,tripleLaw]
  rw [expect_comm α β,mul_pow,mul_assoc]
  have point (y : Y) := pow_le_pow_left₀ (nrm_nonneg _ _) (hA (G y)) 2
  simp only [nrm_sq_expect,mul_pow] at point
  apply (β.expect_mono point).trans
  rw [FiniteLaw.expect_const_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [expect_comm β γ]
  change γ.expect (fun q => β.expect (fun y => G y q^2))≤b^2*π.expect _
  rw [show π.expect (fun z => π.expect (fun s => π.expect (fun t => F (z,s,t)^2))) =
      γ.expect (fun q => π.expect (fun t => F (q.1,q.2,t)^2)) by rw [FiniteLaw.expect_product]]
  rw [←FiniteLaw.expect_const_mul]; apply γ.expect_mono; intro q
  have h := pow_le_pow_left₀ (nrm_nonneg _ _) (hP (fun t => F (q.1,q.2,t))) 2
  rw [mul_pow,nrm_sq_expect,nrm_sq_expect] at h
  apply LE.le.trans _ h
  apply β.expect_mono; intro y; dsimp only [G]; rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (hv y q.1))

omit [Fintype X] [Fintype Y] in
theorem triple_flip (π : FiniteLaw Z) (u : X→Z→ℝ) (v : Y→Z→ℝ) (L : X→Z→ℝ) (P : Y→Z→ℝ)
    (F : Triple Z→ℝ) (x : X×Y) :
    recOp (tripleLaw π) (triple u v L P) F x =
      recOp (tripleLaw π) (triple v u P L) (fun q => F (flip q)) (x.2,x.1) := by
  simp only [recOp,triple,withArm,tripleLaw,FiniteLaw.expect_product, flip]
  apply π.expect_congr; intro z
  rw [expect_comm π π (fun s t => (u x.1 z*L x.1 s)*(v x.2 z*P x.2 t)*F (z,s,t))]
  apply π.expect_congr; intro t; apply π.expect_congr; intro s; ring

theorem triple_right_norm (α : FiniteLaw X) (β : FiniteLaw Y) (π : FiniteLaw Z)
    (u : X→Z→ℝ) (v : Y→Z→ℝ) (L : X→Z→ℝ) (P : Y→Z→ℝ) (hu : ∀ x z, |u x z| ≤ 1)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hV : ∀ F,nrm β (recOp (π.product π) (fun y q => v y q.1*P y q.2) F) ≤ a*nrm (π.product π) F)
    (hL : ∀ F,nrm α (recOp π L F) ≤ b*nrm π F) (F : Triple Z→ℝ) :
    nrm (α.product β) (recOp (tripleLaw π) (triple u v L P) F) ≤ (a*b)*nrm (tripleLaw π) F := by
  have e : recOp (tripleLaw π) (triple u v L P) F=fun x => recOp (tripleLaw π) (triple v u P L) (fun q => F (flip q)) (x.2,x.1) :=
    funext (triple_flip π u v L P F)
  rw [e,nrm_prodComm]
  have h := withArm_norm β α π (fun y q => v y q.1*P y q.2) u L hu ha hb hV hL (fun q => F (flip q))
  rwa [flip_norm] at h

theorem triple_fixed (α : FiniteLaw X) (β : FiniteLaw Y) (π : FiniteLaw Z)
    (u : X→Z→ℝ) (v : Y→Z→ℝ) (L : X→Z→ℝ) (P : Y→Z→ℝ)
    (hu : ∀ x z, |u x z| ≤ 1) (hv : ∀ y z, |v y z| ≤ 1) {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hL : ∀ F,nrm α (recOp π L F)≤a*nrm π F) (hP : ∀ F,nrm β (recOp π P F)≤b*nrm π F) (F : Triple Z→ℝ) :
    nrm (α.product β) (recOp (tripleLaw π) (triple u v L P) F) ≤ (a*b)*nrm (tripleLaw π) F := by
  let ν := α.product β
  let G := fun z x => tensOp π π L P (fun t => F (z,t)) x
  let m := fun z (x : X×Y) => u x.1 z*v x.2 z
  have e (x : X×Y) : recOp (tripleLaw π) (triple u v L P) F x=π.expect (fun z => m z x*G z x) := by
    simp only [recOp,triple,withArm,tripleLaw,FiniteLaw.expect_product,m,G,tensOp,←FiniteLaw.expect_const_mul]
    apply π.expect_congr; intro z; apply π.expect_congr; intro s; apply π.expect_congr; intro t; ring
  apply nrm_le_of_sq_le _ _ (mul_nonneg ha hb)
  rw [nrm_sq_expect]; simp_rw [e]
  apply (ν.expect_mono (fun x => π.mean_sq_le_second_moment (fun z => m z x*G z x))).trans
  rw [expect_comm ν π,nrm_sq_expect,tripleLaw,FiniteLaw.expect_product,←FiniteLaw.expect_const_mul]
  apply π.expect_mono; intro z
  have mm (x : X×Y) : |m z x|≤1 := by dsimp only [m]; rw [abs_mul]; exact (mul_le_mul (hu _ _) (hv _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h := pow_le_pow_left₀ (nrm_nonneg _ _) (tensor_norm α β π π L P ha hb hL hP (fun t => F (z,t))) 2
  rw [nrm_sq_expect,mul_pow,nrm_sq_expect] at h
  apply LE.le.trans _ h; apply ν.expect_mono; intro x; rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (mm x))

end Abstract
end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
