import imbrie.QR3PFrozen
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXEncG

/-! # QR3P · item 1: label invariance of the rule 3′ cells (`Cells3PInvStmt` proved)

The local reach `loc` reads the slot sites `img S` and the opaque leaves only, never the labels, so
two labelings of one shadow have the same `locAt` at every position; hence the same `cells3P`.
Induction along `labelingsC`, as `QPBXEncFInj.usubF_labelingsC`. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL QPBXT QPBXTC CLEx QPBXEncG

namespace QR3P

variable {L : ℕ}

/-- Same `loc`-image at every position. -/
def LocEq (U : Finset ℤ) (a a' : LEx L) : Prop :=
  ∀ p, (atP a p).map (loc U) = (atP a' p).map (loc U)

theorem e3_locEq_un (U : Finset ℤ) (k : UKind L) (S : Finset (Fin L)) (z1 z1' z2 z2' : Config L)
    {a a' : LEx L} (h : LocEq U a a') : LocEq U (.un k S z1 z1' a) (.un k S z2 z2' a') := by
  intro p
  cases p with
  | nil =>
      have := h []
      simp only [atP_nil, Option.map_some] at this
      simp [atP_nil, loc, Option.some.inj this]
  | cons n p =>
      cases n with
      | zero => simpa [atP] using h p
      | succ n => simp [atP]

theorem e3_locEq_word (U : Finset ℤ) (c : ℝ) (S0 : Finset (Fin L)) (z0 z0' y0 y0' : Config L)
    {a0 a0' : LEx L} (m : ℕ) (S : Fin m → Finset (Fin L)) (z z' y y' : Fin m → Config L)
    {as as' : Fin m → LEx L} (h0 : LocEq U a0 a0') (hs : ∀ k, LocEq U (as k) (as' k)) :
    LocEq U (.word c S0 z0 z0' a0 m S z z' as) (.word c S0 y0 y0' a0' m S y y' as') := by
  intro p
  cases p with
  | nil =>
      have h00 := h0 []
      simp only [atP_nil, Option.map_some] at h00
      have hk : ∀ k, loc U (as k) = loc U (as' k) := fun k => by
        have := hs k []
        simp only [atP_nil, Option.map_some, Option.some.injEq] at this
        exact this
      simp only [atP_nil, Option.map_some, loc, Option.some.injEq]
      rw [Option.some.inj h00]
      simp only [hk]
  | cons n p =>
      cases n with
      | zero => simpa [atP] using h0 p
      | succ n =>
          by_cases hn : n < m
          · simpa [atP, hn] using hs ⟨n, hn⟩ p
          · simp [atP, hn]

theorem e3_locEq_labelingsC (pl : PlanC L) (U : Finset ℤ) : ∀ (e : CEx L), ∀ τ ∈ labelingsC pl e,
    ∀ τ' ∈ labelingsC pl e, LocEq U (toL τ) (toL τ')
  | .tex e => by
      intro τ hτ τ' hτ'
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      rw [hτ, hτ']
      intro p; rfl
  | .leaf k X => by
      intro τ hτ τ' hτ'
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      rw [hτ, hτ']
      intro p; rfl
  | .res lg e n sh D => by
      intro τ hτ τ' hτ'
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      rw [hτ, hτ']
      intro p; rfl
  | .pinch e => by
      intro τ hτ τ' hτ'
      simp only [labelingsC] at hτ hτ'
      obtain ⟨w, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
      obtain ⟨w', _, a', ha', rfl⟩ := QPBXLabInj.mem_unItems hτ'
      exact e3_locEq_un U _ _ _ _ _ _ (e3_locEq_labelingsC pl U e a ha a' ha')
  | .offd e => by
      intro τ hτ τ' hτ'
      simp only [labelingsC] at hτ hτ'
      obtain ⟨w, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
      obtain ⟨w', _, a', ha', rfl⟩ := QPBXLabInj.mem_unItems hτ'
      exact e3_locEq_un U _ _ _ _ _ _ (e3_locEq_labelingsC pl U e a ha a' ha')
  | .conj T e => by
      intro τ hτ τ' hτ'
      simp only [labelingsC] at hτ hτ'
      obtain ⟨w, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
      obtain ⟨w', _, a', ha', rfl⟩ := QPBXLabInj.mem_unItems hτ'
      exact e3_locEq_un U _ _ _ _ _ _ (e3_locEq_labelingsC pl U e a ha a' ha')
  | .note m e => by
      intro τ hτ τ' hτ'
      simp only [labelingsC] at hτ hτ'
      split_ifs at hτ hτ'
      · simp only [List.mem_singleton] at hτ hτ'
        rw [hτ, hτ']
        intro p; rfl
      · obtain ⟨w, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
        obtain ⟨w', _, a', ha', rfl⟩ := QPBXLabInj.mem_unItems hτ'
        exact e3_locEq_un U _ _ _ _ _ _ (e3_locEq_labelingsC pl U e a ha a' ha')
  | .word c s m sh => by
      intro τ hτ τ' hτ'
      obtain ⟨w0, a0, z, z', as, _, ha0, _, has, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ
      obtain ⟨v0, b0, u, u', bs, _, hb0, _, hbs, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ'
      exact e3_locEq_word U _ _ _ _ _ _ m _ _ _ _ _ (e3_locEq_labelingsC pl U s a0 ha0 b0 hb0)
        (fun k => e3_locEq_labelingsC pl U (sh k) _ (has k) _ (hbs k))
  | .shell σ c κ0 p n nums cs => by
      intro τ hτ τ' hτ'
      obtain ⟨w0, a0, z, z', as, _, ha0, _, has, rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ
      obtain ⟨v0, b0, u, u', bs, _, hb0, _, hbs, rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ'
      exact e3_locEq_word U _ _ _ _ _ _ n _ _ _ _ _
        (e3_locEq_un U _ _ _ _ _ _ (e3_locEq_labelingsC pl U p a0 ha0 b0 hb0))
        (fun k => e3_locEq_labelingsC pl U (cs k) _ (has k) _ (hbs k))

/-- **3P-INV**: two labelings of one shadow have the same rule 3′ cells. -/
theorem cells3PInv : Cells3PInvStmt := by
  intro L pl e τ τ' hτ hτ' clk N U
  have h := e3_locEq_labelingsC pl U e τ hτ τ' hτ'
  funext p
  have hl : locAt U (toL τ) p = locAt U (toL τ') p := by
    unfold locAt
    rw [h p]
  simp only [cells3P, hl]

end QR3P
