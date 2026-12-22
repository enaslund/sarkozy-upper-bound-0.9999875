module

public import Supplement.PhysicalUpperMergeLayer
public import Supplement.PhysicalUpperMergeGeometry
public import Supplement.PhysicalUpperSoftNineField

/-! Six-query witnesses on the same field reference for SR, RS and the
merge patterns in DR and RD whose two-layer coordinate change is an
automorphism. All inequalities hold on arbitrary block tests. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Rename
set_option maxHeartbeats 1000000
open Sarkozy.PartV Sarkozy.UpperComparison Sarkozy.Structured Sarkozy.PartVLaws Sarkozy.Labellings
open Sarkozy.Extraction Sarkozy.MainTarget

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i,Fact (pr i).Prime]
variable (hne : UpperNonempty pr) (hp : ∀ i,2^47≤pr i) (h3 : ∀ i,pr i%4=3) (r : ℝ)
variable (hr : ∀ i,(√(pr i:ℝ))⁻¹≤r) (r0 : 0≤r) (small : r≤1/1000)
variable (w : Target.Weil) (h4 : ∀ i,FourCycleBound (pr i))

omit [Fintype ι] [DecidableEq ι] in
theorem from_match {e : Fin 2 → Perm} {l₀ l₁ y₀ y₁} (m : Matches e l₀ l₁ y₀ y₁)
    (x : Vertices .E .E (Fin 2) → BlockLabel pr)
    (h : ∀ j,∀ i,quadraticChar (ZMod (pr i)) (x (y₁ j) i-x (y₀ j) i)=1) (j) (i) :
    quadraticChar (ZMod (pr i)) (x (onLayers e (l₁ j)) i-x (onLayers e (l₀ j)) i)=1 := by
  obtain ⟨v,ha,hb⟩ := m j
  rw [beq_iff_eq.mp ha,beq_iff_eq.mp hb]
  exact h v i

section Strict
open Nine.Strict
variable [∀ i,Nonempty (Half (ZMod (pr i)))] [∀ i,Nonempty (Full (ZMod (pr i)))]

noncomputable def srLayer (φ : pattern (.S,.R)) : Layer pr hne r (.S,.R) φ 2.416 2.416 := by
  let D := fieldLaw pr hne (0,0) hp h3
  apply fromFull (t:=(.S,.R)) (φ:=φ) pr hne (ofLayer (t:=(.S,.S)) pr hne D) srMap (fun _ => ee_auto _) (fun _ => ee_auto _) (ee_auto _)
  · intro x hx
    exact from_match pr (sr_queries φ) x (D.supported_queries x hx)
  · intro f g
    have h := raw_bound (t:=(.S,.S)) pr hne D (fieldFullBounds pr hne (0,0) hp h3 r hr r0 (by linarith)) f g
    rw [show (1.208:ℝ)+1.208=2.416 by norm_num] at h
    exact h

noncomputable def rsLayer (φ : pattern (.R,.S)) : Layer pr hne r (.R,.S) φ 2.416 2.416 := by
  let D := fieldLaw pr hne (0,0) hp h3
  apply fromFull (t:=(.R,.S)) (φ:=φ) pr hne (ofLayer (t:=(.S,.S)) pr hne D) (rsMap φ) (fun _ => ee_auto _) (fun _ => ee_auto _) (ee_auto _)
  · intro x hx
    exact from_match pr (rs_queries φ) x (D.supported_queries x hx)
  · intro f g
    have h := raw_bound (t:=(.S,.S)) pr hne D (fieldFullBounds pr hne (0,0) hp h3 r hr r0 (by linarith)) f g
    rw [show (1.208:ℝ)+1.208=2.416 by norm_num] at h
    exact h
end Strict

open Nine.Soft.Stars.Insertion

noncomputable def drDirect (φ : pattern (.D,.R)) (hφ : φ.1≠0) : Layer pr hne r (.D,.R) φ
    ((Nine.perSym 1+Nine.perSkew 1:ℚ):ℝ) ((Nine.perSym 1+Nine.perSkew 1:ℚ):ℝ) := by
  let D := correctedField (k:=1) pr hne (φ.1,(0:Fin 2)) (ds_changes φ.1 hφ) hp h3 w h4
  apply fromFull (t:=(.D,.R)) (φ:=φ) pr hne (ofLayer (t:=(Nine.Soft.st 1)) pr hne D) (fun _ => drLocal) (fun _ => local_dr_auto) (fun _ => local_dr_auto) local_dr_auto
  · intro x hx
    exact from_match pr (dr_queries φ hφ) x (D.supported_queries x hx)
  · intro f g
    rw [Rat.cast_add]
    exact raw_bound (t:=Nine.Soft.st 1) pr hne D (pricedFullBounds (k:=1) pr hne (φ.1,(0:Fin 2)) (ds_changes φ.1 hφ) hp h3 w h4 r r0 hr small) f g

noncomputable def rdDirect (φ : pattern (.R,.D)) (hφ : φ.1.2≠2) : Layer pr hne r (.R,.D) φ
    ((Nine.perSym 2+Nine.perSkew 2:ℚ):ℝ) ((Nine.perSym 2+Nine.perSkew 2:ℚ):ℝ) := by
  let D := correctedField (k:=2) pr hne ((0:Fin 2),(0:Fin 3)) sd_changes hp h3 w h4
  apply fromFull (t:=(.R,.D)) (φ:=φ) pr hne (ofLayer (t:=(Nine.Soft.st 2)) pr hne D) (fun _ => rdLocal φ) (fun _ => ef_auto _) (fun _ => ef_auto _) (ef_auto _)
  · intro x hx
    exact from_match pr (rd_queries φ hφ) x (D.supported_queries x hx)
  · intro f g
    rw [Rat.cast_add]
    exact raw_bound (t:=Nine.Soft.st 2) pr hne D (pricedFullBounds (k:=2) pr hne ((0:Fin 2),(0:Fin 3)) sd_changes hp h3 w h4 r r0 hr small) f g

end Sarkozy.RecordInduction.UpperRepair.Rename
