module

public import Supplement.SelectedUpperRowLayerFoldVerified
public import Sarkozy.JointRows.Restrict

/-! The signed star block on the independent six-site reference is the only
order-one spectral quantity after multiplying the conditional reference by
its injectivity probability. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.ExtractionK
  Sarkozy.JointRows Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords Sarkozy.Peyre
open LayerCycles (Y)
variable {p : ℕ} [Fact p.Prime]
variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b))

noncomputable def refStar (s : Exterior.Sign) (x y : I→ZMod p) : ℝ :=
  Coll.starKer s (reindex p x) (reindex p y)

def ProductLower (a : ℝ) : Prop :=
  let lam := prodRef hp h3 W b hb
  ∀ v : EuclideanSpace ℝ ((I→ZMod p) ⊕ (I→ZMod p)),
    -(a*(√(p:ℝ))⁻¹)*‖v‖^2 ≤ Restrict.qTc lam (refStar matchSign) (refStar sign) v

theorem injective_precise : 1-61/(p:ℝ) ≤ prob (prodRef hp h3 W b hb) Function.Injective := by
  have h := Cuts.prob_injective_ge (coord hp h3 W b hb) (κ:=(4001/1000:ℝ))
    (fun i u=>by simpa only [ZMod.card] using LayerCycles.coord_density hp h3 W b hb i.1 i.2 u)
  simp only [ZMod.card] at h
  rw [show (Fintype.card I).choose 2=15 by decide] at h
  push_cast at h
  apply le_trans _ h
  have p0 : (0:ℝ)≤p := Nat.cast_nonneg _
  have c := div_le_div_of_nonneg_right (by norm_num : 15*(4001/1000:ℝ)≤61) p0
  rw [←mul_div_assoc]
  linarith only [c]

theorem strict_lower {a : ℝ} (ha : 0≤a) (spectral : ProductLower hp h3 W b hb a) (f g : Flat p→ℝ) :
    let μ := flatRef hp h3 W b hb
    let I0 := 1-61/(p:ℝ)
    (-(a*(√(p:ℝ))⁻¹/I0))*(nrm μ f^2+nrm μ g^2) ≤
      RowsA.stForm μ (Coll.starKer matchSign) (Coll.starKer sign) (cen μ f) (cen μ g) := by
  intro μ I0
  let lam := prodRef hp h3 W b hb
  let ρ := strictRef hp h3 W b hb
  let P := prob lam Function.Injective
  let f' := fun x=>cen μ f (reindex p x)
  let g' := fun x=>cen μ g (reindex p x)
  have hf : ρ.expect f'=0 := by rw [←lawEquiv_expect ρ (reindex p) (cen μ f)];exact expect_cen μ f
  have hg : ρ.expect g'=0 := by rw [←lawEquiv_expect ρ (reindex p) (cen μ g)];exact expect_cen μ g
  have lift := Restrict.hrestr_holds lam Function.Injective (injective_pos hp h3 W b hb)
    (refStar matchSign) (refStar sign) f' g' hf hg
  have spec := spectral (Restrict.iotaC lam Function.Injective f' g')
  rw [lift.2] at spec
  have eq : RowsA.stForm μ (Coll.starKer matchSign) (Coll.starKer sign) (cen μ f) (cen μ g) =
    RowsA.stForm ρ (refStar matchSign) (refStar sign) f' g' := by
    unfold RowsA.stForm
    simp only [μ,flatRef,lawEquiv_kf]
    rfl
  rw [eq,lift.1]
  have p0 : 0<P := injective_pos hp h3 W b hb
  have Ipos : 0<I0 := by
    have high : (10:ℝ)^14≤p := by exact_mod_cast hp
    have pp : (0:ℝ)<p := by linarith
    dsimp only [I0]
    rw [sub_pos,div_lt_iff₀ pp]
    linarith
  have IP : I0≤P := injective_precise hp h3 W b hb
  have norm (u : Flat p→ℝ) : nrm ρ (fun x=>cen μ u (reindex p x))^2≤nrm μ u^2 := by
    rw [←lawEquiv_nrm ρ (reindex p) (cen μ u)]
    exact pow_le_pow_left₀ (FiveType.nrm_nonneg μ _) (RowsA.nrm_cen_le μ u) 2
  have nr := add_le_add (norm f) (norm g)
  change nrm ρ f'^2+nrm ρ g'^2≤_ at nr
  have fac : 0≤a*(√(p:ℝ))⁻¹ := by positivity
  have e := mul_le_mul_of_nonneg_left nr fac
  have div := div_le_div_of_nonneg_left fac Ipos IP
  have d := mul_le_mul_of_nonneg_right div (add_nonneg (sq_nonneg (nrm μ f)) (sq_nonneg (nrm μ g)))
  have step : -(a*(√(p:ℝ))⁻¹)*(nrm μ f^2+nrm μ g^2) ≤
      Restrict.qTc lam (refStar matchSign) (refStar sign) (Restrict.iotaC lam Function.Injective f' g') := by
    linarith only [e,spec]
  have u := div_le_div_of_nonneg_right step p0.le
  change _≤_ / P
  apply le_trans _ u
  convert neg_le_neg d using 1 <;> ring

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint
