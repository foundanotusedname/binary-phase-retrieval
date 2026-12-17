import Pilot.PhaseRecovery.Recovery

/-! Count operations in the sparse-table algorithm. A pass examines every key,
including after a failed test. A linear membership search uses at most one
comparison per entry. Finite sets used as loop domains have no repetitions.
The second component is the charge for the specified traversal, independent
of the evaluation strategy used by Lean for propositions. -/
open Finset
namespace PhaseRecovery.Scan
variable {G ι : Type*} [AddCommGroup G] [DecidableEq G]

abbrev Work (α : Type*) := α × ℕ

def cost (s : Finset ι) (p : ι → Work Bool) : ℕ := ∑ i ∈ s, ((p i).2 + 1)

def select (s : Finset ι) (p : ι → Work Bool) : Work (Finset ι) :=
  (s.filter fun i => (p i).1 = true, cost s p)

def every (s : Finset ι) (p : ι → Work Bool) : Work Bool :=
  (decide (∀ i ∈ s, (p i).1 = true), cost s p)

theorem cost_le (s : Finset ι) (p : ι → Work Bool) (n : ℕ)
    (hp : ∀ i ∈ s, (p i).2 ≤ n) : cost s p ≤ s.card * (n+1) := by
  simpa using (sum_le_sum (s := s) (f := fun i => (p i).2 + 1)
    (g := fun _ => n+1) (fun i hi => Nat.add_le_add_right (hp i hi) 1))

/-- One comparison, one count read and one addition per input record. -/
def lookup (S : Finset G) (T : G → ℕ) (d : G) : Work ℕ :=
  (∑ x ∈ S, (if x = d then T x else 0), ∑ _x ∈ S, 3)

theorem lookup_spec (X : Finset G) (d : G) : (lookup (supp X) (C X) d).1 = C X d := by
  by_cases h : d ∈ supp X
  · simp [lookup,h]
  · have hz : C X d = 0 := by rw [diff_mem_iff] at h; omega
    simp [lookup,h,hz]

/-- Count translated matches using a linear search in the candidate for each start. -/
def row (V : Finset G) (d : G) : Work ℕ :=
  let a := select V fun x => (decide (x+d ∈ V),V.card+1)
  (a.1.card,a.2+V.card)

theorem row_spec (V : Finset G) (d : G) : (row V d).1 = C V d := by
  simp [row,select,C]

def anchor (S : Finset G) (q r : G) : Work (Finset G) :=
  select S fun z => (decide (z-q ∈ S ∧ z-r ∈ S),2*(S.card+1)+1)

theorem anchor_spec (S : Finset G) (q r : G) : (anchor S q r).1 = candidatePool S q r := by
  simp [anchor,select,candidatePool]

def neighbors (S : Finset G) (T : G → ℕ) (V : Finset G) (b : G) : Work (Finset G) :=
  select V fun a =>
    let t := lookup S T (a-b)
    let u := row V (a-b)
    (decide (t.1 < u.1 ∧ a ≠ b), t.2+u.2+4)

theorem neighbors_spec (X V : Finset G) (b : G) :
    (neighbors (supp X) (C X) V b).1 = excessNeighbors (C X) V b := by
  simp [neighbors,select,lookup_spec,row_spec,excessNeighbors]

def prune (S : Finset G) (T : G → ℕ) (V : Finset G) : Work (Finset G) :=
  select V fun b =>
    let e := neighbors S T V b
    let t := lookup S T 0
    (decide (e.1.card < t.1),e.2 + V.card + t.2 + 1)

theorem prune_spec (X V : Finset G) : (prune (supp X) (C X) V).1 = screen (C X) V := by
  simp [prune,select,neighbors_spec,lookup_spec,screen]

def testKey (S : Finset G) (T : G → ℕ) (Y : Finset G) (d : G) : Work Bool :=
  let t := lookup S T d
  let u := row Y d
  (decide (t.1 = u.1),t.2+u.2+1)

/-- Traverse all input keys and all output pairs. Repeated differences need no sorting. -/
def check (S : Finset G) (T : G → ℕ) (Y : Finset G) : Work Bool :=
  let a := every S (testKey S T Y)
  let b := every (Y ×ˢ Y) fun p =>
    let t := testKey S T Y (p.2-p.1)
    (t.1,t.2+1)
  (a.1 && b.1, a.2+b.2+1)

theorem check_spec (X Y : Finset G) :
    (check (supp X) (C X) Y).1 = true ↔ C X = C Y := by
  rw [← verify_iff]
  simp only [check,every,testKey,lookup_spec,row_spec,Bool.and_eq_true,
    decide_eq_true_eq,verify,Finset.forall_mem_union]
  simp only [supp,Finset.forall_mem_image]

def rowCost (s : ℕ) := s*(s+1+1)+s

def pruneCost (s : ℕ) := s*(s*(s*3+rowCost s+4+1)+s+s*3+1+1)

def checkCost (s : ℕ) := s*(s*3+rowCost s+1+1)+(s*s)*(s*3+rowCost s+1+1+1)+1

theorem row_cost (V : Finset G) (d : G) : (row V d).2 = rowCost V.card := by
  simp [row,select,cost,rowCost]

theorem prune_bound {s : ℕ} (S : Finset G) (T : G → ℕ) (V : Finset G)
    (hs : S.card ≤ s) (hv : V.card ≤ s) : (prune S T V).2 ≤ pruneCost s := by
  simp [prune,select,neighbors,cost,row_cost,lookup,pruneCost,rowCost]
  gcongr

private theorem nat_mul (a b : ℕ) : a • b = a*b := by simp

theorem check_bound {s : ℕ} (S : Finset G) (T : G → ℕ) (Y : Finset G)
    (hs : S.card ≤ s) (hy : Y.card ≤ s) : (check S T Y).2 ≤ checkCost s := by
  simp only [check,every,testKey,cost,row_cost,lookup,checkCost,sum_const,nat_mul,card_product]
  have hr : rowCost Y.card ≤ rowCost s := by unfold rowCost; gcongr
  have he := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right 3 hs) hr) 1) 1
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul hs he)
    (Nat.mul_le_mul (Nat.mul_le_mul hy hy) (Nat.add_le_add_right he 1))) 1

/-- Indexing the output by its generating key avoids testing equality of sets. -/
def indices (S : Finset G) : Finset (G ⊕ G × G) := S.disjSum (S ×ˢ S)

def trial (S : Finset G) (T : G → ℕ) : G ⊕ G × G → Work (Finset G)
  | .inl d => ({0,d}, 3)
  | .inr p =>
    let v := anchor S p.1 p.2
    let u := prune S T v.1
    (u.1,v.2+u.2)

def accept (S : Finset G) (T : G → ℕ) (i : G ⊕ G × G) : Work Bool :=
  let y := trial S T i
  let t := check S T y.1
  (t.1,y.2+t.2)

def run (S : Finset G) (T : G → ℕ) : Work (Finset (G ⊕ G × G)) :=
  select (indices S) (accept S T)

theorem trial_card (S : Finset G) (T : G → ℕ) (i : G ⊕ G × G) :
    (trial S T i).1.card ≤ S.card+2 := by
  cases i with
  | inl d =>
    simp only [trial]
    exact (card_insert_le _ _).trans (by simp)
  | inr p =>
    simp only [trial,prune,anchor,select]
    exact (card_filter_le _ _).trans ((card_filter_le _ _).trans (by omega))

theorem trial_set (X : Finset G) :
    ((indices (supp X)).image fun i => (trial (supp X) (C X) i).1) = trials (supp X) (C X) := by
  ext Y
  simp only [mem_image,trials,mem_union]
  constructor
  · rintro ⟨d|p,h,e⟩
    · exact Or.inl ⟨d,by simpa [indices] using h,e⟩
    · exact Or.inr ⟨p,by simpa [indices] using h,by simpa only [trial,anchor_spec,prune_spec] using e⟩
  · rintro (⟨d,h,e⟩ | ⟨p,h,e⟩)
    · exact ⟨.inl d,by simpa [indices] using h,e⟩
    · exact ⟨.inr p,by simpa [indices] using h,by simpa only [trial,anchor_spec,prune_spec] using e⟩

theorem run_spec (X : Finset G) :
    ((run (supp X) (C X)).1.image fun i => (trial (supp X) (C X) i).1) = recover (supp X) (C X) := by
  unfold recover
  rw [← trial_set X]
  ext Y
  simp only [run,select,mem_image,mem_filter,accept,check_spec,verify_iff]
  constructor
  · rintro ⟨i,⟨hi,hc⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,hc⟩
  · rintro ⟨⟨i,hi,rfl⟩,hc⟩
    exact ⟨i,⟨hi,hc⟩,rfl⟩

def trialCost (s : ℕ) := 3 + (s*(2*(s+1)+1+1)+pruneCost s)

theorem trial_bound (S : Finset G) (T : G → ℕ) (i : G ⊕ G × G) :
    (trial S T i).2 ≤ trialCost S.card := by
  cases i with
  | inl d => exact Nat.le_add_right _ _
  | inr p =>
    refine le_trans ?_ (Nat.le_add_left _ _)
    apply Nat.add_le_add
    · simp only [anchor,select,cost,sum_const,nat_mul,le_refl]
    · exact prune_bound S T _ le_rfl (card_filter_le _ _)

theorem run_bound (S : Finset G) (T : G → ℕ) :
    (run S T).2 ≤ (S.card+S.card*S.card)*(trialCost S.card+checkCost (S.card+2)+1) := by
  have h : (indices S).card = S.card+S.card*S.card := by simp [indices]
  unfold run select
  rw [← h]
  apply cost_le
  intro i _
  exact Nat.add_le_add (trial_bound S T i)
    (check_bound S T _ (Nat.le_add_right _ _) (trial_card S T i))

theorem sixth_degree (s : ℕ) :
    (s+s*s)*(trialCost s+checkCost (s+2)+1) ≤ 256*(s+1)^6 := by
  unfold trialCost pruneCost checkCost rowCost
  ring_nf
  gcongr <;> omega

theorem recovery_cost (X : Finset G) (hne : X.Nonempty) (hm : 256^2*M X^2 ≤ X.card^5) :
    (run (supp X) (C X)).2 ≤ 256*((supp X).card+1)^6 ∧
    (run (supp X) (C X)).1.Nonempty ∧
    ∀ i ∈ (run (supp X) (C X)).1, C X = C (trial (supp X) (C X) i).1 ∧
      Congruent X (trial (supp X) (C X) i).1 := by
  obtain ⟨h,hc,_⟩ := recovery_15A X hne hm
  rw [← run_spec X] at h hc
  exact ⟨(run_bound _ _).trans (sixth_degree _),Finset.image_nonempty.mp h,
    fun i hi => hc _ (mem_image_of_mem _ hi)⟩

end PhaseRecovery.Scan
#print axioms PhaseRecovery.Scan.check_spec
#print axioms PhaseRecovery.Scan.run_spec
#print axioms PhaseRecovery.Scan.recovery_cost


