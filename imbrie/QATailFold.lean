import imbrie.QATailBracket

/-! # Folding all generators retains the two crossing implications -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX

namespace QATail
variable {L : ℕ} {O R : Finset ℕ} {a b : ℕ} {Y : State L} {A : Op L}

def aggregate {m : ℕ} (R : Finset ℕ) (D : Fin m → Finset ℕ) :=
  R ∪ Finset.univ.biUnion D

theorem aggregate_cons {m : ℕ} (R : Finset ℕ) (D : Fin (m+1) → Finset ℕ) :
    aggregate R D = aggregate (R ∪ D 0) (fun k : Fin m => D k.succ) := by
  ext x
  simp only [aggregate,Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro (h|⟨k,h⟩)
    · exact Or.inl (Or.inl h)
    · cases k using Fin.cases with
      | zero => exact Or.inl (Or.inr h)
      | succ k => exact Or.inr ⟨k,h⟩
  · rintro ((h|h)|⟨k,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨0,h⟩
    · exact Or.inr ⟨k.succ,h⟩

theorem Signal.fold (d : Barrier O a b) {m : ℕ} {D : Fin m → Finset ℕ} {φ : Fin m → Op L}
    (seed : Signal Y a b R A) (gens : ∀ k, Signal Y a b (D k) (φ k))
    (hseed : ∀ k, ∀ x ∈ R, x ∈ D k → x ∈ O)
    (hgen : ∀ j k, j ≠ k → ∀ x ∈ D j, x ∈ D k → x ∈ O)
    (hn : QPBXMono.G A φ ≠ 0) :
    Signal Y a b (aggregate R D) (QPBXMono.G A φ) := by
  induction m generalizing A R with
  | zero =>
    simpa only [aggregate, Finset.univ_eq_empty, Finset.biUnion_empty, Finset.union_empty,
      QPBXMono.G, List.ofFn_zero, List.foldl_nil] using seed
  | succ m ih =>
    have he : QPBXMono.G A φ = QPBXMono.G (PX.comm (φ 0) A) (fun k : Fin m => φ k.succ) := by
      simp only [QPBXMono.G, List.ofFn_succ, List.foldl_cons]
    rw [he] at hn ⊢
    rw [aggregate_cons]
    have h0 : PX.comm (φ 0) A ≠ 0 := by
      intro h
      apply hn
      rw [h]
      exact QRM7.QCurrentTail.fold_comm_zero _
    apply ih (Signal.merge d seed (gens 0) (hseed 0) h0) (fun k => gens k.succ) _ _ hn
    · intro k x hx
      rcases Finset.mem_union.mp hx with h|h
      · exact hseed _ _ h
      · exact hgen 0 k.succ (Ne.symm (Fin.succ_ne_zero k)) _ h
    · exact fun j k h => hgen j.succ k.succ (fun heq => h (Fin.succ_injective _ heq))

end QATail
