import Pilot.PhaseRecovery.TapeAllPools

open Finset
namespace PhaseRecovery.Tape.KeyExpr
open Uniform LinearPool

/-- Read the binary list of pools, then apply the paper's one-pass screen to a row.
    The bound here is for generating the list of rows. -/
theorem screen_row (qs : List ℕ) (X : Finset (Space qs)) (s : Stream) (hi : Input qs X s)
    (hn : 3 ≤ X.card) (hm : 256^2*M X^2 ≤ X.card^5) :
    ∃ bs k, allPools s = some (bs,k) ∧ k ≤ allCap s.length ∧
      ∃ b ∈ bs, ∃ a : Space qs,
        screen (C X) (restore (supp X) b) = X.image (fun x => a+x) := by
  obtain ⟨bs,k,he,hk,V,hv,a,hs,hb⟩ := allPools_15A qs X s hi hn hm
  obtain ⟨b,hb',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  have h := screen_eq (X.image (fun x => a+x)) _ hs hb
  rw [C_shift X a] at h
  exact ⟨bs,k,he,hk,b,hb',a,h⟩

/-- The very same rows serve every homometric input. -/
theorem pools_transfer (qs : List ℕ) (X Z : Finset (Space qs)) (s : Stream) (hi : Input qs X s)
    (hc : C X = C Z) : Input qs Z s := by
  have hs : supp X = supp Z := by
    ext x
    rw [diff_mem_iff,diff_mem_iff,hc]
  unfold Input at hi ⊢
  rw [hc,hs] at hi
  exact hi

theorem simultaneous_screen (qs : List ℕ) (X : Finset (Space qs)) (s : Stream) (hi : Input qs X s)
    (hn : 3 ≤ X.card) (hm : 256^2*M X^2 ≤ X.card^5) :
    ∃ bs k, allPools s = some (bs,k) ∧ bs.length = (supp X).card^2 ∧ k ≤ allCap s.length ∧
    ∀ Z : Finset (Space qs), C X = C Z → ∃ b ∈ bs, ∃ a : Space qs,
      screen (C X) (restore (supp X) b) = Z.image (fun x => a+x) := by
  obtain ⟨bs,k,he,hl,_,hk,_⟩ := allPools_spec qs X s hi
  refine ⟨bs,k,he,hl,hk,?_⟩
  intro Z hz
  have sz : X.card = Z.card := same_size hz
  have mz : M X = M Z := M_congr hz
  have hs : supp X = supp Z := by ext x; rw [diff_mem_iff,diff_mem_iff,hz]
  have hn' : 3 ≤ Z.card := by omega
  have hm' : 256^2*M Z^2 ≤ Z.card^5 := by rw [← sz,← mz];exact hm
  obtain ⟨ds,u,hd,_,hb⟩ := screen_row qs Z s (pools_transfer qs X Z s hi hz) hn' hm'
  obtain rfl := (Prod.mk.inj (Option.some.inj (hd.symm.trans he))).1
  rw [hz,hs]
  exact hb

/-- A single list of masks contains a small translated pool for each solution. -/
theorem simultaneous_small (qs : List ℕ) (X : Finset (Space qs)) (s : Stream) (hi : Input qs X s)
    (hn : 3 ≤ X.card) :
    ∃ bs k, allPools s = some (bs,k) ∧ bs.length = (supp X).card^2 ∧ k ≤ allCap s.length ∧
    ∀ Z : Finset (Space qs), C X = C Z → ∃ b ∈ bs, ∃ a : Space qs,
      Z.image (fun x => a+x) ⊆ restore (supp X) b ∧
      (restore (supp X) b).card ≤ X.card + poolSlack X := by
  obtain ⟨bs,k,he,hl,_,hk,hv⟩ := allPools_spec qs X s hi
  refine ⟨bs,k,he,hl,hk,?_⟩
  intro Z hz
  have sz : X.card = Z.card := same_size hz
  have hs : supp X = supp Z := by ext x; rw [diff_mem_iff,diff_mem_iff,hz]
  have ht : poolSlack X = poolSlack Z := by
    rw [← (read_parameters X).1,← (read_parameters Z).1,hs,hz]
  obtain ⟨q,hq,r,hr,a,hy,hd⟩ := pool_witness Z (by omega)
  rw [hs] at hv
  have hrow := (hv _).mpr ⟨q,hq,r,hr,rfl⟩
  obtain ⟨b,hb,hbr⟩ := List.mem_map.mp (List.mem_toFinset.mp hrow)
  refine ⟨b,hb,a,?_,?_⟩
  · rw [hs,hbr]; exact hy
  · rw [hs,hbr,sz,ht]; exact hd

/-- The explicit cost of generating all masks is bounded uniformly in the moduli. -/
theorem allCap_polynomial : ∃ P : Polynomial ℕ, ∀ t : ℕ, P.eval t = allCap t := by
  let x := (Polynomial.X : Polynomial ℕ)
  let f := x*(20*(x+1+1)^2)+x*(2*(x+1)+2)+2*x
  let m := x+2*x+(5*x^2+2*x)+x^2*(f+(2*x+1))
  let b := x^2*(2*x+1)+x^2*(2*x+1)+1
  let v := x+2*x+m+x^2*(2*x+1)+x*b
  refine ⟨x+2*x+x^2*v,?_⟩
  intro t
  simp only [x,f,m,b,v,allCap,poolCap,matrixCap,tableCharge,fetchCap,Bits.unitCost,bitCap,
    Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_X,Polynomial.eval_one,one_mul]

end PhaseRecovery.Tape.KeyExpr
#print axioms PhaseRecovery.Tape.KeyExpr.screen_row
#print axioms PhaseRecovery.Tape.KeyExpr.pools_transfer
#print axioms PhaseRecovery.Tape.KeyExpr.simultaneous_screen
#print axioms PhaseRecovery.Tape.KeyExpr.simultaneous_small
#print axioms PhaseRecovery.Tape.KeyExpr.allCap_polynomial
