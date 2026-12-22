module

public import Supplement.PhysicalUpperStrictOldHalf

/-! Sharp symmetric and skew differences for the four SS patterns at one prime. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict
open Sarkozy.F7Repair Sarkozy.Recentering Sarkozy.Cuts

variable {p : ℕ} [Fact p.Prime] [Nonempty (Half (ZMod p))] [Nonempty (Full (ZMod p))]

omit [Fact p.Prime] [Nonempty (Half (ZMod p))] [Nonempty (Full (ZMod p))] in
theorem old_eq (hp : 2^47≤p) :
    let r := (√(p:ℝ))⁻¹
    81/((p:ℝ)-89)=Prices.old r*r := by
  intro r
  rw [Prices.old,show r^2=1/(p:ℝ) from r_square]
  have h : (90:ℝ)≤p := by exact_mod_cast (show 90≤p by omega)
  have pp : 0<(p:ℝ) := by linarith
  have e : 1-89*(1/(p:ℝ))=((p:ℝ)-89)/p := by field_simp
  rw [e]
  calc _ = 81*(r^2*(p:ℝ))/((p:ℝ)-89) := by rw [show r^2=1/(p:ℝ) from r_square]; field_simp
       _ = _ := by field_simp

/-- The one-prime symmetric and skew comparison costs are each 1.208/√p.
The second inequality also records the stronger skew price before rounding. -/
theorem prime_comparison (φ : Pattern) (hp : 2^47≤p) (h3 : p%4=3) (f g : Half (ZMod p) → ℝ)
    (hf : (FiniteLaw.uniform _).expect f=0) (hg : (FiniteLaw.uniform _).expect g=0) :
    let μ := FiniteLaw.uniform (Half (ZMod p))
    let r := (√(p:ℝ))⁻¹
    let Q := pairForm (repaired φ hp h3) Prod.fst Prod.snd
    let D a b := Q a b-oldForm a b
    let n := nrm μ f*nrm μ g
    |(D f g+D g f)/2|≤1.208*r*n ∧ |(D f g-D g f)/2|≤1.208*r*n := by
  intro μ r Q D n
  obtain ⟨hs,ha,_⟩ := corrected φ hp h3 f g hf hg
  have hO := old_bound (by omega : 90≤p) f g hf hg
  have e : 81/((p:ℝ)-89)=Prices.old r*r := old_eq hp
  rw [e,mul_assoc (Prices.old r*r)] at hO
  have rr : 0≤r := by dsimp [r]; positivity
  have nn : 0≤n := mul_nonneg (nrm_nonneg _ _) (nrm_nonneg _ _)
  have cap := Prices.physical_gates p hp
  have cost {x : ℝ} (hx : x≤1.208) : x*r*n≤1.208*r*n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx rr) nn
  have sym : (D f g+D g f)/2=(Q f g+Q g f)/2-oldForm f g := by dsimp only [D]; rw [old_symm g f];ring
  have skew : (D f g-D g f)/2=(Q f g-Q g f)/2 := by dsimp only [D]; rw [old_symm g f]; ring
  rw [sym,skew]
  refine ⟨(abs_sub _ _).trans ((add_le_add hs hO).trans ?_),ha.trans (cost cap.2.2.2.1)⟩
  calc _ = (Prices.skew r+Prices.old r)*r*n := by dsimp only [μ,n,r];ring
       _ ≤ _ := cost cap.2.2.2.2.1

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict
