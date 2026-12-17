import Pilot.PhaseRecovery.Controller

open Finset
namespace PhaseRecovery.Uniform
open Encoding LinearPool Lattice

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- The same program must work at every cardinality covered by the promise. -/
def Solvable (P : ℕ → ℕ → ℕ → Prop) (width : Finset G → ℕ) : Prop :=
  ∃ (f : Solver G) (cost : Charge G) (Q : Polynomial ℕ), Program f cost ∧ Recovers P f ∧
    ∀ X : Finset G, X.Nonempty → P X.card (E X) (M X) →
      cost (supp X) (C X) ≤ Q.eval (width (supp X))

theorem lift_solvable (P : ℕ → ℕ → ℕ → Prop) (d : ℕ) (h : Solvable P lineLength) :
    Solvable P (latticeLength (d := d)) := by
  obtain ⟨f,c,Q,hf,hr,hc⟩ := h
  refine ⟨_,_,forwardPolynomial d Q,Program.lift d hf,to_lattice d P f hr,?_⟩
  intro X hx hp
  have hi := code_inj_sums (radius_pos (supp X)) (box_radius (supp X))
  obtain ⟨Y,hy,hn,he,hm,hs,ht⟩ := reduction_witness hx hi (C X) (fun _ _ => rfl)
  have hb := hc Y ⟨0,hy⟩ (by rwa [hn,he,hm])
  rw [hs,ht] at hb
  exact forward_bound _ _ _ hb

theorem project_solvable (P : ℕ → ℕ → ℕ → Prop) {d : ℕ} (i : Fin d)
    (h : Solvable P (latticeLength (d := d))) : Solvable P lineLength := by
  obtain ⟨f,c,Q,hf,hr,hc⟩ := h
  refine ⟨_,_,reversePolynomial d Q,Program.project i hf,to_line i P f hr,?_⟩
  intro X hx hp
  have hi : Set.InjOn (axis i) (sums (supp X)) := (axis_injective i).injOn
  obtain ⟨Y,hy,hn,he,hm,hs,ht⟩ := reduction_witness hx hi (C X) (fun _ _ => rfl)
  have hb := hc Y ⟨0,hy⟩ (by rwa [hn,he,hm])
  rw [hs,ht] at hb
  exact reverse_bound i _ _ _ hb

def threshold (c ξ : ℝ) (n _e m : ℕ) := 0 < n ∧ (m:ℝ) ≤ c * (n:ℝ)^ξ

def Guarantee (width : Finset G → ℕ) (c ξ : ℝ) : Prop :=
  (∀ X Z : Finset G, threshold c ξ X.card (E X) (M X) → C X = C Z → Congruent X Z) ∧
    Solvable (threshold c ξ) width

theorem guarantee_iff {d : ℕ} (hd : 0 < d) (c ξ : ℝ) :
    Guarantee (latticeLength (d := d)) c ξ ↔ Guarantee lineLength c ξ := by
  exact and_congr (dimension_iff hd (threshold c ξ))
    ⟨project_solvable _ ⟨0,hd⟩,lift_solvable _ d⟩

def exponents (width : Finset G → ℕ) : Set ℝ :=
  {ξ | ∃ c : ℝ, 0 < c ∧ Guarantee width c ξ}

theorem exponents_eq {d : ℕ} (hd : 0 < d) :
    exponents (latticeLength (d := d)) = exponents lineLength := by
  ext ξ
  exact exists_congr (fun c => and_congr_right (fun _ => guarantee_iff hd c ξ))

theorem five_halves : (5/2:ℝ) ∈ exponents lineLength := by
  have hp (n e m : ℕ) (h : threshold (1/256) (5/2) n e m) : promise n e m := by
    unfold promise
    apply h.2.trans
    rw [mul_comm (1/256:ℝ)]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  obtain ⟨Q,hQ⟩ := line_work
  refine ⟨1/256,by norm_num,?_,solveLine,totalWork true,Q,Program.enumeration,?_,?_⟩
  · intro X Z h he
    exact uniqueness_real X Z he (by linarith [h.2])
  · exact fun X hx h => line_recovers X hx (hp _ _ _ h)
  · exact fun X hx h => (hQ X hx (hp _ _ _ h)).trans (nat_eval_mono Q (line_count _))

theorem upper_three : (3:ℝ) ∈ upperBounds (exponents lineLength) := by
  rintro ξ ⟨c,hc,hu,_⟩
  exact unique_upper (show ξ ∈ uniqueExponents ℤ from
    ⟨c,hc,fun X Z hx he hm => hu X Z ⟨card_pos.mpr hx,hm⟩ he⟩)

theorem recovery_supremum {d : ℕ} (hd : 0 < d) :
    5/2 ≤ sSup (exponents lineLength) ∧
    sSup (exponents lineLength) = sSup (exponents (latticeLength (d := d))) ∧
    sSup (exponents (latticeLength (d := d))) ≤ 3 := by
  rw [exponents_eq hd]
  exact ⟨le_csSup ⟨3,upper_three⟩ five_halves,rfl,csSup_le ⟨_,five_halves⟩ upper_three⟩

end PhaseRecovery.Uniform
#print axioms PhaseRecovery.Uniform.guarantee_iff
#print axioms PhaseRecovery.Uniform.recovery_supremum
