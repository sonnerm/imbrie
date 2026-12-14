import imbrie.QPBXLabAsm
import imbrie.QPBXM2R
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXR1

/-! # QPBXLabRec · REC-O: the kept rows of the two-pass code `toTermO` (package C9' LAB-RUN)

Proof of `QPBXLab.RecRowsOStmt` (frozen in `QPBXLabAsm`), as `QPBXLabRec.recRowsO`.

Route (mirror of `QPBXM2R.hRecRowsC`).  `PS f₁ f₂ c r r' X` says: the program of `f₁` (pass 1) takes the
running label `r` to `r'` and emits rows `X₁`; the program of `revL f₂` (pass 2, reversed) takes `r'` back
to `r` and emits rows `X₂`; `X₁ ++ X₂` is a permutation of `X`.  The machine facts are that a port is an
XOR (`flipSet_flipSet`), the marker `mkO` is a no-op, and a node reads its rows as
`(zl, zr) = (label at entry, label at row time)`: in pass 1 a forward slot reads `(T, T′)`; in the
reversed pass 2 an adjoint slot is entered with the pass-1 exit label (target `T`, since `B = T`) and its
rows are read after the reversed kids restored the pass-1 entry label (target `T′`, `A = T′`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPT2Code QPBXT

namespace QPBXLabRec

open QPBXLab QPBXR1 QPBXM2R

/-! ## Reversal and ports -/

theorem revL_append : ∀ a b : List Flow, revL (a ++ b) = revL b ++ revL a
  | [], b => by simp [revL]
  | f :: a, b => by simp [revL, revL_append a b, List.append_assoc]

theorem revF_portOf (c : ℤ) (ch : Finset ℤ) : revF (portOf c ch) = portOf c ch := by
  unfold portOf
  split_ifs <;> rfl

theorem flipSet_flipSet (r : ℤ → Bool) (ch : Finset ℤ) : flipSet (flipSet r ch) ch = r := by
  funext x
  simp only [flipSet]
  cases r x <;> cases decide (x ∈ ch) <;> rfl

theorem FSpec_mk (c : ℤ) (r : ℤ → Bool) : FSpec [mkO] c r r [] := by
  intro s hc hr
  have h1 : xorAt s.zr (s.cur + 1) [] = r := by
    rw [← hr]
    funext x
    simp [xorAt, bitAt]
  refine ⟨{ s with zr := r }, ?_, hc, rfl, rfl, rfl, by simp, rfl, rfl, rfl⟩
  have := exec_port 1 [] s
  rw [h1] at this
  exact this

/-! ## The two-pass trace predicate -/

section Trace
variable {L : ℕ}

/-- Pass 1 `f₁` takes `r` to `r'`; pass 2 reversed, `revL f₂`, takes `r'` back to `r`; the rows of the
two passes together are a permutation of `X`. -/
def PS (f1 f2 : List Flow) (c : ℤ) (r r' : ℤ → Bool) (X : List KRow) : Prop :=
  ∃ X1 X2 : List KRow, (X1 ++ X2).Perm X ∧ FSpec f1 c r r' X1 ∧ FSpec (revL f2) c r' r X2

theorem perm_swap4 (A B C D : List KRow) : (A ++ B ++ (D ++ C)).Perm (A ++ C ++ (B ++ D)) := by
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append]
  omega

theorem PS_perm {f1 f2 : List Flow} {c : ℤ} {r r' : ℤ → Bool} {X Y : List KRow}
    (h : PS f1 f2 c r r' X) (hp : X.Perm Y) : PS f1 f2 c r r' Y := by
  obtain ⟨X1, X2, h0, h1, h2⟩ := h
  exact ⟨X1, X2, h0.trans hp, h1, h2⟩

theorem PS_nil (c : ℤ) (r : ℤ → Bool) : PS [] [] c r r [] :=
  ⟨[], [], List.Perm.refl _, FSpec_nil c r, FSpec_nil c r⟩

theorem PS_append {a1 a2 b1 b2 : List Flow} {c : ℤ} {r r' r'' : ℤ → Bool} {X Y : List KRow}
    (h : PS a1 a2 c r r' X) (h' : PS b1 b2 c r' r'' Y) :
    PS (a1 ++ b1) (a2 ++ b2) c r r'' (X ++ Y) := by
  obtain ⟨X1, X2, h0, h1, h2⟩ := h
  obtain ⟨Y1, Y2, h0', h1', h2'⟩ := h'
  refine ⟨X1 ++ Y1, Y2 ++ X2, ?_, FSpec_append h1 h1', ?_⟩
  · exact (perm_swap4 X1 Y1 X2 Y2).trans (h0.append h0')
  · rw [revL_append]
    exact FSpec_append h2' h2

theorem PS_node {k1 k2 : List Flow} (d : ℤ) {c : ℤ} {r r' : ℤ → Bool} {X : List KRow}
    (h : PS k1 k2 (c + d) r r' X) :
    PS [Flow.node d Kind.word k1 []] [Flow.node d Kind.word k2 []] c r r' X := by
  obtain ⟨X1, X2, h0, h1, h2⟩ := h
  refine ⟨X1, X2, h0, ?_, ?_⟩
  · have := FSpec_node d k1 [] c r r' X1 [] h1 (fun _ _ _ _ => rfl)
    rwa [List.append_nil] at this
  · have e : revL [Flow.node d Kind.word k2 []] = [Flow.node d Kind.word (revL k2) []] := rfl
    rw [e]
    have := FSpec_node d (revL k2) [] c r' r X2 [] h2 (fun _ _ _ _ => rfl)
    rwa [List.append_nil] at this

/-! ### One labeled slot, both passes -/

theorem PS_slot (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (Xin Xown : List KRow)
    (hW : W ⊆ QPBXT.img (Finset.univ : Finset (Fin L))) (hCl : Cl L r)
    (hin : ∀ c' r1, Cl L r1 → PS (inner c' r1).1 (inner c' r1).2.1 c' r1 (inner c' r1).2.2 Xin)
    (hownF : ∀ (c' : ℤ) (s : MSt), s.cur = c' → s.zl = flipSet r (chargeOf r W T) →
      s.zr = flipSet (inner c' (flipSet r (chargeOf r W T))).2.2
        (chargeOf (inner c' (flipSet r (chargeOf r W T))).2.2 W T') →
      (rows c').map (mkRow s) = Xown)
    (hownA : ∀ (c' : ℤ) (s : MSt), s.cur = c' →
      s.zl = flipSet (inner c' (flipSet r (chargeOf r W T'))).2.2
        (chargeOf (inner c' (flipSet r (chargeOf r W T'))).2.2 W T) →
      s.zr = flipSet r (chargeOf r W T') → (rows c').map (mkRow s) = Xown) :
    PS (slotO c r W T T' inner rows).1 (slotO c r W T T' inner rows).2.1 c r
      (slotO c r W T T' inner rows).2.2 (Xin ++ Xown) := by
  have hin' : ∀ c' r1, ∃ X1 X2 : List KRow, Cl L r1 → (X1 ++ X2).Perm Xin ∧
      FSpec (inner c' r1).1 c' r1 (inner c' r1).2.2 X1 ∧
      FSpec (revL (inner c' r1).2.1) c' (inner c' r1).2.2 r1 X2 := by
    intro c' r1
    by_cases h : Cl L r1
    · obtain ⟨X1, X2, h1, h2, h3⟩ := hin c' r1 h
      exact ⟨X1, X2, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨[], [], fun h' => absurd h' h⟩
  choose X1 X2 hX using hin'
  unfold slotO
  simp only []
  generalize adjO r W T T' = o
  cases o
  · -- forward slot
    simp only [Bool.false_eq_true, ↓reduceIte]
    set c' : ℤ := if h : W.Nonempty then W.min' h else c with hc'
    set r1 := flipSet r (chargeOf r W T) with hr1
    have hcl1 : Cl L r1 := cl_flip hCl ((chargeOf_sub r W T).trans hW)
    set kr := inner c' r1 with hkr
    obtain ⟨hperm, h1, h2⟩ := hX c' r1 hcl1
    have hcc : c + (c' - c) = c' := by omega
    refine ⟨X1 c' r1 ++ Xown, X2 c' r1, ?_, ?_, ?_⟩
    · rw [List.perm_iff_count] at hperm ⊢
      intro a
      have := hperm a
      simp only [List.count_append] at this ⊢
      omega
    · have hk : FSpec ([] ++ kr.1 ++ [portOf c' (chargeOf kr.2.2 W T')]) (c + (c' - c)) r1
          (flipSet kr.2.2 (chargeOf kr.2.2 W T')) (X1 c' r1) := by
        rw [hcc]
        have := FSpec_append (FSpec_append (FSpec_nil c' r1) h1)
          (FSpec_portOf c' (chargeOf kr.2.2 W T') kr.2.2)
        simpa using this
      have hn := FSpec_node (c' - c) _ (rows c') c r1 (flipSet kr.2.2 (chargeOf kr.2.2 W T'))
        (X1 c' r1) Xown hk
        (fun s hs1 hs2 hs3 => hownF c' s (by rw [hs1, hcc]) hs2 hs3)
      have ha := FSpec_append (FSpec_portOf c (chargeOf r W T) r) hn
      simpa using ha
    · have e : revL [portOf c (chargeOf r W T),
          Flow.node (c' - c) Kind.word ([] ++ kr.2.1 ++ [portOf c' (chargeOf kr.2.2 W T')]) []] =
          [Flow.node (c' - c) Kind.word ([portOf c' (chargeOf kr.2.2 W T')] ++ revL kr.2.1) [],
            portOf c (chargeOf r W T)] := by
        simp [revL, revF, revL_append, revF_portOf]
      rw [e]
      have hk : FSpec ([portOf c' (chargeOf kr.2.2 W T')] ++ revL kr.2.1) (c + (c' - c))
          (flipSet kr.2.2 (chargeOf kr.2.2 W T')) r1 (X2 c' r1) := by
        rw [hcc]
        have hp := FSpec_portOf c' (chargeOf kr.2.2 W T')
          (flipSet kr.2.2 (chargeOf kr.2.2 W T'))
        rw [flipSet_flipSet] at hp
        have := FSpec_append hp h2
        simpa using this
      have hn := FSpec_node (c' - c) _ ([] : List (ℕ × ℤ × ℕ)) c
        (flipSet kr.2.2 (chargeOf kr.2.2 W T')) r1 (X2 c' r1) []
        hk (fun _ _ _ _ => rfl)
      have ha := FSpec_append hn (FSpec_portOf c (chargeOf r W T) r1)
      rw [hr1, flipSet_flipSet] at ha
      simpa using ha
  · -- adjoint slot
    simp only [↓reduceIte]
    set c' : ℤ := if h : W.Nonempty then W.min' h else c with hc'
    set r1 := flipSet r (chargeOf r W T') with hr1
    have hcl1 : Cl L r1 := cl_flip hCl ((chargeOf_sub r W T').trans hW)
    set kr := inner c' r1 with hkr
    obtain ⟨hperm, h1, h2⟩ := hX c' r1 hcl1
    have hcc : c + (c' - c) = c' := by omega
    refine ⟨X1 c' r1, X2 c' r1 ++ Xown, ?_, ?_, ?_⟩
    · rw [List.perm_iff_count] at hperm ⊢
      intro a
      have := hperm a
      simp only [List.count_append] at this ⊢
      omega
    · have hk : FSpec ([mkO] ++ kr.1 ++ [portOf c' (chargeOf kr.2.2 W T)]) (c + (c' - c)) r1
          (flipSet kr.2.2 (chargeOf kr.2.2 W T)) (X1 c' r1) := by
        rw [hcc]
        have := FSpec_append (FSpec_append (FSpec_mk c' r1) h1)
          (FSpec_portOf c' (chargeOf kr.2.2 W T) kr.2.2)
        simpa using this
      have hn := FSpec_node (c' - c) _ ([] : List (ℕ × ℤ × ℕ)) c r1
        (flipSet kr.2.2 (chargeOf kr.2.2 W T)) (X1 c' r1) []
        hk (fun _ _ _ _ => rfl)
      have ha := FSpec_append (FSpec_portOf c (chargeOf r W T') r) hn
      simpa using ha
    · have e : revL [portOf c (chargeOf r W T'),
          Flow.node (c' - c) Kind.word ([mkO] ++ kr.2.1 ++ [portOf c' (chargeOf kr.2.2 W T)])
            (rows c')] =
          [Flow.node (c' - c) Kind.word ([portOf c' (chargeOf kr.2.2 W T)] ++ revL kr.2.1 ++ [mkO])
            (rows c'), portOf c (chargeOf r W T')] := by
        simp [revL, revF, revL_append, revF_portOf, mkO]
      rw [e]
      have hk : FSpec ([portOf c' (chargeOf kr.2.2 W T)] ++ revL kr.2.1 ++ [mkO]) (c + (c' - c))
          (flipSet kr.2.2 (chargeOf kr.2.2 W T)) r1 (X2 c' r1) := by
        rw [hcc]
        have hp := FSpec_portOf c' (chargeOf kr.2.2 W T)
          (flipSet kr.2.2 (chargeOf kr.2.2 W T))
        rw [flipSet_flipSet] at hp
        have := FSpec_append (FSpec_append hp h2) (FSpec_mk c' r1)
        simpa using this
      have hn := FSpec_node (c' - c) _ (rows c') c
        (flipSet kr.2.2 (chargeOf kr.2.2 W T)) r1 (X2 c' r1) Xown
        hk (fun s hs1 hs2 hs3 => hownA c' s (by rw [hs1, hcc]) hs2 hs3)
      have ha := FSpec_append hn (FSpec_portOf c (chargeOf r W T') r1)
      rw [hr1, flipSet_flipSet] at ha
      simpa using ha

theorem slotO_cl (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (hW : W ⊆ QPBXT.img (Finset.univ : Finset (Fin L))) (hCl : Cl L r)
    (hin : ∀ c' r1, Cl L r1 → Cl L (inner c' r1).2.2) :
    Cl L (slotO c r W T T' inner rows).2.2 := by
  unfold slotO
  simp only []
  exact cl_flip (hin _ _ (cl_flip hCl ((chargeOf_sub r W _).trans hW)))
    ((chargeOf_sub _ W _).trans hW)

/-! ### The spine -/

theorem spineO_ps {m : ℕ} (g : Fin m → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (a : Fin m → ℤ) (X : Fin m → List KRow)
    (hg : ∀ k c' r', Cl L r' → PS (g k c' r').1 (g k c' r').2.1 c' r' (g k c' r').2.2 (X k))
    (hcl : ∀ k c' r', Cl L r' → Cl L (g k c' r').2.2) :
    ∀ (l : List (Fin m)) (p : ℤ) (r : ℤ → Bool), Cl L r →
      PS (spineO g a l p r).1 (spineO g a l p r).2.1 p r (spineO g a l p r).2.2 (l.map X).flatten
  | [], p, r, _ => by
      simpa [spineO] using PS_nil p r
  | k :: ks, p, r, hr => by
      have h1 := hg k (a k) r hr
      have c1 := hcl k (a k) r hr
      have h2 := spineO_ps g a X hg hcl ks (a k) (g k (a k) r).2.2 c1
      have h3 := PS_append h1 h2
      have h4 := PS_node (c := p) (a k - p) (k1 := (g k (a k) r).1 ++ (spineO g a ks (a k) (g k (a k) r).2.2).1)
        (k2 := (g k (a k) r).2.1 ++ (spineO g a ks (a k) (g k (a k) r).2.2).2.1)
        (by rw [add_sub_cancel]; exact h3)
      simpa [spineO] using h4

theorem spineO_cl {m : ℕ} (g : Fin m → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (a : Fin m → ℤ) (hcl : ∀ k c' r', Cl L r' → Cl L (g k c' r').2.2) :
    ∀ (l : List (Fin m)) (p : ℤ) (r : ℤ → Bool), Cl L r → Cl L (spineO g a l p r).2.2
  | [], _, _, hr => hr
  | k :: ks, _, r, hr => spineO_cl g a hcl ks (a k) _ (hcl k (a k) r hr)

theorem word_stepO {m : ℕ} (g : Fin m → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (a : Fin m → ℤ) (X : Fin m → List KRow) (x0 : List Flow × List Flow × (ℤ → Bool))
    (X0 : List KRow) (c : ℤ) (r : ℤ → Bool)
    (hx0 : PS x0.1 x0.2.1 c r x0.2.2 X0) (hc0 : Cl L x0.2.2)
    (hg : ∀ k c' r', Cl L r' → PS (g k c' r').1 (g k c' r').2.1 c' r' (g k c' r').2.2 (X k))
    (hcl : ∀ k c' r', Cl L r' → Cl L (g k c' r').2.2) (ord : List (Fin m))
    (hord : ord.Perm (List.finRange m)) :
    PS (x0.1 ++ (spineO g a ord c x0.2.2).1) (x0.2.1 ++ (spineO g a ord c x0.2.2).2.1) c r
      (spineO g a ord c x0.2.2).2.2 (X0 ++ ((List.finRange m).map X).flatten) :=
  PS_append hx0 (PS_perm (spineO_ps g a X hg hcl ord c x0.2.2 hc0) (mem_perm_flatten X hord))

/-! ### The labeled term -/

section Fl
variable (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)

theorem flO_cl : ∀ (τ : LEx L) (c : ℤ) (r : ℤ → Bool), Cl L r →
    Cl L (flO plusAt val keep τ c r).2.2
  | .opq _, _, _, h => h
  | .un k S z z' a, c, r, h => by
      rw [flO]
      exact slotO_cl c r _ _ _ _ _ (img_sub_univ S) h (fun c' r1 h1 => flO_cl a c' r1 h1)
  | .word c0 S0 z0 z0' a0 m S z z' as, c, r, h => by
      dsimp only [flO]
      refine spineO_cl _ _ ?_ _ _ _ ?_
      · intro k c' r' h'
        exact slotO_cl c' r' (img (S k)) _ _ (fun c'' r'' => flO plusAt val keep (as k) c'' r'')
          (fun _ => []) (img_sub_univ _) h' (fun c'' r1 h1 => flO_cl (as k) c'' r1 h1)
      · exact slotO_cl c r _ _ _ _ _ (img_sub_univ S0) h (fun c' r1 h1 => flO_cl a0 c' r1 h1)

/-- **The two-pass trace of a labeled term.** -/
theorem flO_spec : ∀ (τ : LEx L), LOK τ → ∀ (c : ℤ) (r : ℤ → Bool), Cl L r →
    PS (flO plusAt val keep τ c r).1 (flO plusAt val keep τ c r).2.1 c r (flO plusAt val keep τ c r).2.2
      (keptRowsOf plusAt val keep τ)
  | .opq _, _, c, r, _ => by
      simpa [flO, keptRowsOf, shellRows] using PS_nil c r
  | .un k S z z' a, hl, c, r, hr => by
      rw [keptRowsOf_un, flO]
      refine PS_slot c r (img S) _ _ _ _ _ _ (img_sub_univ S) hr
        (fun c' r1 h1 => flO_spec a hl.2 c' r1 h1) ?_ ?_
      · intro c' s hs1 hs2 hs3
        cases k with
        | shell σ c0 κ n cs =>
            obtain ⟨hS, hσ⟩ := hl.1
            subst hS
            exact shell_rows plusAt val keep σ hσ z z' r _ hr
              (flO_cl plusAt val keep a c' _
                (cl_flip hr ((chargeOf_sub _ _ _).trans (img_sub_univ σ.S))))
              s c' hs1 hs2 hs3
        | _ => rfl
      · intro c' s hs1 hs2 hs3
        cases k with
        | shell σ c0 κ n cs =>
            obtain ⟨hS, hσ⟩ := hl.1
            subst hS
            exact shell_rows plusAt val keep σ hσ z z' _ r
              (flO_cl plusAt val keep a c' _
                (cl_flip hr ((chargeOf_sub _ _ _).trans (img_sub_univ σ.S)))) hr
              s c' hs1 hs2 hs3
        | _ => rfl
  | .word c0 S0 z0 z0' a0 m S z z' as, hl, c, r, hr => by
      rw [keptRowsOf_word]
      dsimp only [flO]
      have h0 := PS_slot c r (img S0) (tgt S0 z0 (plusAt 0)) (tgt S0 z0' (plusAt 0))
        (fun c' r' => flO plusAt val keep a0 c' r') (fun _ => []) (keptRowsOf plusAt val keep a0) []
        (img_sub_univ _) hr (fun c' r1 h1 => flO_spec a0 hl.1 c' r1 h1)
        (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      have hc0 := slotO_cl c r (img S0) (tgt S0 z0 (plusAt 0)) (tgt S0 z0' (plusAt 0))
        (fun c' r' => flO plusAt val keep a0 c' r') (fun _ => []) (img_sub_univ _) hr
        (fun c' r1 h1 => flO_cl plusAt val keep a0 c' r1 h1)
      have hg : ∀ (k : Fin m) (c' : ℤ) (r' : ℤ → Bool), Cl L r' →
          PS (slotO c' r' (img (S k)) (tgt (S k) (z k) (plusAt 0))
            (tgt (S k) (z' k) (plusAt 0)) (fun c'' r'' => flO plusAt val keep (as k) c'' r'')
            (fun _ => [])).1
            (slotO c' r' (img (S k)) (tgt (S k) (z k) (plusAt 0))
            (tgt (S k) (z' k) (plusAt 0)) (fun c'' r'' => flO plusAt val keep (as k) c'' r'')
            (fun _ => [])).2.1 c' r'
            (slotO c' r' (img (S k)) (tgt (S k) (z k) (plusAt 0))
            (tgt (S k) (z' k) (plusAt 0)) (fun c'' r'' => flO plusAt val keep (as k) c'' r'')
            (fun _ => [])).2.2 (keptRowsOf plusAt val keep (as k)) := by
        intro k c' r' h'
        have := PS_slot c' r' (img (S k)) (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
          (fun c'' r'' => flO plusAt val keep (as k) c'' r'') (fun _ => [])
          (keptRowsOf plusAt val keep (as k)) [] (img_sub_univ _) h'
          (fun c'' r1 h1 => flO_spec (as k) (hl.2 k) c'' r1 h1)
          (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
        exact PS_perm this (by simp)
      have hcl : ∀ (k : Fin m) (c' : ℤ) (r' : ℤ → Bool), Cl L r' →
          Cl L (slotO c' r' (img (S k)) (tgt (S k) (z k) (plusAt 0))
            (tgt (S k) (z' k) (plusAt 0)) (fun c'' r'' => flO plusAt val keep (as k) c'' r'')
            (fun _ => [])).2.2 := by
        intro k c' r' h'
        exact slotO_cl c' r' (img (S k)) _ _ (fun c'' r'' => flO plusAt val keep (as k) c'' r'')
          (fun _ => []) (img_sub_univ _) h' (fun c'' r1 h1 => flO_cl plusAt val keep (as k) c'' r1 h1)
      rw [List.append_nil] at h0
      exact word_stepO _ _ _ _ _ _ _ h0 hc0 hg hcl _ (List.mergeSort_perm _ _)

end Fl

end Trace

/-- **REC-O (proved).** -/
theorem recRowsO : QPBXLab.RecRowsOStmt := by
  intro F γ L ω j i t cut keep piv τ hτ
  have hl : LOK τ.toL := QPBXTC.lok_toL τ (QPBXTC.clok_labelingsC_root cut F γ ω j i t τ hτ)
  set plusAt := plusRun F γ ω L with hplus
  set val := QPT2RL.actRow F γ L ω with hval
  set e := key F γ ω L j i with he
  set q := CD.lo e + 1 with hq
  set H := locHist F γ L ω j e with hH
  set b := maskBits (F.n γ).τ0 ω q (mQ e) with hb
  let T : Term := toTermO plusAt val keep q piv τ.toL
  have hprog : prog F γ L ω j e T = [.push] ++ histOps T.piv q H ++ [.pop, .mask b] ++
      compile T.flow := rfl
  let s0 : MSt := { init q with stack := [(q, fun _ => false, fun _ => false)] }
  have e0 : execOps [.push] (init q) = some s0 := rfl
  obtain ⟨s1, h1, k1, km, kh, kp⟩ := run_histOps T.piv H q s0 rfl
  have hr1 : s1.rows = [] := (rows_histOps T.piv H q s0 s1 h1).trans rfl
  let s2 : MSt := ⟨q, fun _ => false, fun _ => false, [], s1.mask ∪ sitesOf q b, s1.hist,
    s1.rows, s1.piv⟩
  have e2 : execOps [.pop, .mask b] s1 = some s2 := by
    simp [execOps, QPT2Cat.step, k1, s0, s2]
  obtain ⟨X1, X2, hXp, hk1, hk2⟩ := flO_spec plusAt val keep τ.toL hl q (fun _ => false)
    (fun _ _ => rfl)
  have hk : FSpec ((flO plusAt val keep τ.toL q fun _ => false).1 ++
      revL (flO plusAt val keep τ.toL q fun _ => false).2.1) (q + 0) (fun _ => false)
      (fun _ => false) (X1 ++ X2) := by
    rw [add_zero]; exact FSpec_append hk1 hk2
  have hn := FSpec_node 0 _ [] q (fun _ => false) _ _ [] hk (fun _ _ _ _ => rfl)
  obtain ⟨s3, h3, -, -, -, -, hro, -, -, -⟩ := hn s2 rfl rfl
  have hrun : execOps (prog F γ L ω j e T) (init q) = some s3 := by
    rw [hprog, execOps_append, execOps_append, execOps_append, e0, Option.bind_some, h1,
      Option.bind_some, e2, Option.bind_some]
    have : compileL [Flow.node 0 Kind.word
        ((flO plusAt val keep τ.toL q fun _ => false).1 ++
          revL (flO plusAt val keep τ.toL q fun _ => false).2.1) []] =
        compile T.flow := by simp [compileL, T, toTermO]
    rw [← this]; exact h3
  have hs2 : s2.rows = [] := hr1
  unfold QPBX.keptRows QPBX.recSt
  show ((execOps (prog F γ L ω j e T) (init q)).getD (init 0)).rows |>.Perm _
  rw [hrun]
  simp only [Option.getD_some]
  rw [hro, hs2]
  simpa using hXp

end QPBXLabRec
