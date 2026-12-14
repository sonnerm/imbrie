import imbrie.QPBXEncFAsm
import imbrie.QPBXLabEnc
import imbrie.QPBXLabRec
import imbrie.QPBXM2R
import imbrie.QPBXMEx
import imbrie.QPBXR1
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPT2Cover

/-! # QPBXEncFRec · REC-F: the kept rows of the charge-flow code `toTermF`

Proof of `QPBXEncF.RecRowsFStmt` (frozen in `QPBXEncFAsm`), as `QPBXEncFRec.recRowsF`, and the
consequences for KEPT-F and the assembly. Log: `QP_ENCFREC_log.md`.

**Route** (mirror of `QPBXLabRec.recRowsO`, whose two-pass trace predicate `PS` is reused). The
new encoder emits, besides the slots of `toTermO`:
* leaf ports and reading-point jumps (`portOf`): XORs, undone in the reversed pass 2
  (`PS_portOf`);
* the `conj` hull ports (`portsG`): the groups of a charge `ch ⊆ ndS T` partition `ch`
  (`sameRun` is an equivalence on `ndS T`), so the list of their ports XORs exactly `ch`, in either
  order (`PS_portsG`);
* the side header (`mkA`, `mkB`): empty ports, no-ops (`PS_empties`);
* slots oriented by the guide (`slotF o`): the proof of `PS_slot` never used that `o = adjO`
  (`PS_slotF`);
* the spine in the order `topoF`, a permutation of all factors (`topoF_perm`).
None of the extra flows carries a row, and every node still reads its rows with the labels set to
the oriented targets on its sites. The trace (`flF_spec`) holds for **every guide** and every set
`U` of tracked sites; `recRowsG` is the root statement for an arbitrary guide, `recRowsF` its
specialisation to `gOpt`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPBXM QPT2Cat QPT2Cover QPT2Code QPBXT

namespace QPBXEncFRec

open QPBXLab QPBXR1 QPBXM2R QPBXLabRec QPBXEncF QPBXTC
open QPBXTC.CLEx (toL)

/-! ## 1. Ports and groups -/

section Ports
variable {L : ℕ}

theorem flipSet_union (r : ℤ → Bool) (A B : Finset ℤ) (h : Disjoint A B) :
    flipSet (flipSet r A) B = flipSet r (A ∪ B) := by
  funext x
  by_cases hA : x ∈ A
  · have hB : x ∉ B := Finset.disjoint_left.1 h hA
    simp [flipSet, hA, hB]
  · by_cases hB : x ∈ B <;> simp [flipSet, hA, hB]

/-- **A list of pairwise disjoint hull ports XORs their union.** -/
theorem FSpec_ports (c : ℤ) : ∀ (l : List (Finset ℤ)), l.Pairwise Disjoint →
    ∀ (r : ℤ → Bool) (ch : Finset ℤ), (∀ x, x ∈ ch ↔ ∃ G ∈ l, x ∈ G) →
      FSpec (l.map (portOf c)) c r (flipSet r ch) []
  | [], _, r, ch, hch => by
      have e1 : ch = ∅ := by
        ext x
        simp [hch x]
      have e : flipSet r ch = r := by
        funext x
        simp [flipSet, e1]
      rw [e]
      exact FSpec_nil c r
  | G :: l, hp, r, ch, hch => by
      rw [List.pairwise_cons] at hp
      set ch' := ch.filter fun x => ∃ G' ∈ l, x ∈ G' with hch'd
      have hch' : ∀ x, x ∈ ch' ↔ ∃ G' ∈ l, x ∈ G' := by
        intro x
        rw [hch'd, Finset.mem_filter, hch x]
        constructor
        · exact fun h => h.2
        · rintro ⟨G', hG', hx⟩
          exact ⟨⟨G', List.mem_cons_of_mem _ hG', hx⟩, G', hG', hx⟩
      have hd : Disjoint G ch' := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨G', hG', hx2⟩ := (hch' x).1 hx'
        exact Finset.disjoint_left.1 (hp.1 G' hG') hx hx2
      have hu : G ∪ ch' = ch := by
        ext x
        rw [Finset.mem_union, hch' x, hch x]
        simp
      have h := FSpec_append (FSpec_portOf c G r) (FSpec_ports c l hp.2 (flipSet r G) ch' hch')
      rw [flipSet_union r G ch' hd, hu] at h
      simpa using h

theorem sameRun_symm {A : Finset ℤ} {x y : ℤ} (h : sameRun A x y) : sameRun A y x := by
  intro w h1 h2
  exact h w (by rwa [min_comm]) (by rwa [max_comm])

theorem sameRun_trans {A : Finset ℤ} {x y z : ℤ} (h1 : sameRun A x y) (h2 : sameRun A y z) :
    sameRun A x z := by
  intro w hw1 hw2
  by_cases hc : min x y ≤ w ∧ w ≤ max x y
  · exact h1 w hc.1 hc.2
  · exact h2 w (by omega) (by omega)

theorem sameRun_refl {A : Finset ℤ} {x : ℤ} (h : x ∈ A) : sameRun A x x := by
  intro w h1 h2
  have : w = x := by
    rw [min_self] at h1
    rw [max_self] at h2
    omega
  rw [this]
  exact h

/-- The groups of a charge inside `A` cover it exactly. -/
theorem mem_grp_union {A ch : Finset ℤ} (h : ch ⊆ A) (x : ℤ) :
    x ∈ ch ↔ ∃ G ∈ (grp A ch).toList, x ∈ G := by
  simp only [Finset.mem_toList, grp, Finset.mem_image]
  constructor
  · intro hx
    exact ⟨_, ⟨x, hx, rfl⟩, Finset.mem_filter.2 ⟨hx, sameRun_refl (h hx)⟩⟩
  · rintro ⟨G, ⟨y, -, rfl⟩, hx⟩
    exact (Finset.mem_filter.1 hx).1

theorem grp_disj_of_ne {A ch G G' : Finset ℤ} (hG : G ∈ grp A ch) (hG' : G' ∈ grp A ch)
    (hne : G ≠ G') : Disjoint G G' := by
  simp only [grp, Finset.mem_image] at hG hG'
  obtain ⟨x, -, rfl⟩ := hG
  obtain ⟨y, -, rfl⟩ := hG'
  rw [Finset.disjoint_left]
  intro w hw hw'
  apply hne
  have hxw := (Finset.mem_filter.1 hw).2
  have hyw := (Finset.mem_filter.1 hw').2
  ext v
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hv, h⟩
    exact ⟨hv, sameRun_trans (sameRun_trans hyw (sameRun_symm hxw)) h⟩
  · rintro ⟨hv, h⟩
    exact ⟨hv, sameRun_trans (sameRun_trans hxw (sameRun_symm hyw)) h⟩

/-- **The groups of a charge are pairwise disjoint.** -/
theorem grp_disj (A ch : Finset ℤ) : (grp A ch).toList.Pairwise Disjoint :=
  List.Pairwise.imp_of_mem
    (fun ha hb hne => grp_disj_of_ne (Finset.mem_toList.1 ha) (Finset.mem_toList.1 hb) hne)
    (grp A ch).nodup_toList

theorem revL_map_portOf (c : ℤ) :
    ∀ l : List (Finset ℤ), revL (l.map (portOf c)) = l.reverse.map (portOf c)
  | [] => rfl
  | G :: l => by
      simp [revL, revL_map_portOf c l, revF_portOf]

/-- **The `conj` hull ports, both passes**: an XOR by the charge, undone in the reversed pass. -/
theorem PS_portsG (c : ℤ) (A ch : Finset ℤ) (h : ch ⊆ A) (r : ℤ → Bool) :
    PS (portsG c A ch) (portsG c A ch) c r (flipSet r ch) [] := by
  refine ⟨[], [], by simp, FSpec_ports c _ (grp_disj A ch) r ch (mem_grp_union h), ?_⟩
  rw [portsG, revL_map_portOf]
  have hp : (grp A ch).toList.reverse.Pairwise Disjoint :=
    List.pairwise_reverse.2 ((grp_disj A ch).imp fun hd => hd.symm)
  have := FSpec_ports c _ hp (flipSet r ch) ch (fun x => by rw [mem_grp_union h x]; simp)
  rwa [flipSet_flipSet] at this

/-- **A single port (leaf charge, reading-point jump), both passes.** -/
theorem PS_portOf (c : ℤ) (ch : Finset ℤ) (r : ℤ → Bool) :
    PS [portOf c ch] [portOf c ch] c r (flipSet r ch) [] := by
  refine ⟨[], [], by simp, FSpec_portOf c ch r, ?_⟩
  have e : revL [portOf c ch] = [portOf c ch] := by simp [revL, revF_portOf]
  rw [e]
  have := FSpec_portOf c ch (flipSet r ch)
  rwa [flipSet_flipSet] at this

/-- An empty port (a marker) is a no-op. -/
theorem FSpec_empty (d c : ℤ) (r : ℤ → Bool) : FSpec [Flow.port d []] c r r [] := by
  intro s hc hr
  have h1 : xorAt s.zr (s.cur + d) [] = s.zr := by
    funext x
    simp [xorAt, bitAt]
  refine ⟨s, ?_, hc, rfl, hr, rfl, by simp, rfl, rfl, rfl⟩
  rw [exec_port, h1]

theorem FSpec_empties (c : ℤ) (r : ℤ → Bool) :
    ∀ l : List Flow, (∀ f ∈ l, ∃ d, f = Flow.port d []) → FSpec l c r r []
  | [], _ => FSpec_nil c r
  | f :: l, h => by
      obtain ⟨d, rfl⟩ := h f List.mem_cons_self
      have := FSpec_append (FSpec_empty d c r)
        (FSpec_empties c r l fun g hg => h g (List.mem_cons_of_mem _ hg))
      simpa using this

theorem revL_empties : ∀ l : List Flow, (∀ f ∈ l, ∃ d, f = Flow.port d []) →
    ∀ f ∈ revL l, ∃ d, f = Flow.port d []
  | [], _, f, hf => by simp [revL] at hf
  | a :: l, h, f, hf => by
      simp only [revL, List.mem_append, List.mem_singleton] at hf
      rcases hf with hf | rfl
      · exact revL_empties l (fun g hg => h g (List.mem_cons_of_mem _ hg)) f hf
      · obtain ⟨d, rfl⟩ := h a List.mem_cons_self
        exact ⟨d, rfl⟩

theorem PS_empties (l : List Flow) (h : ∀ f ∈ l, ∃ d, f = Flow.port d []) (c : ℤ)
    (r : ℤ → Bool) : PS l l c r r [] :=
  ⟨[], [], by simp, FSpec_empties c r l h, FSpec_empties c r _ (revL_empties l h)⟩

/-- **The side header is a list of markers.** -/
theorem hdrF_empties (g : Gd) (pos : List ℕ) (m : ℕ) :
    ∀ f ∈ hdrF g pos m, ∃ d, f = Flow.port d [] := by
  intro f hf
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hf
  split_ifs
  · exact ⟨3, rfl⟩
  · exact ⟨2, rfl⟩

theorem ndS_sub (X : Op L) : ndS X ⊆ QPBXT.img (Finset.univ : Finset (Fin L)) :=
  img_sub_univ _

theorem usubF_sub : ∀ τ : LEx L, usubF τ ⊆ QPBXT.img (Finset.univ : Finset (Fin L))
  | .opq _ => by simp [usubF]
  | .un _ S _ _ a => by
      rw [usubF]
      exact Finset.union_subset (img_sub_univ S) (usubF_sub a)
  | .word _ S0 _ _ a0 _ S _ _ as => by
      rw [usubF]
      refine Finset.union_subset (Finset.union_subset (img_sub_univ S0) (usubF_sub a0)) ?_
      exact Finset.biUnion_subset.2 fun k _ =>
        Finset.union_subset (img_sub_univ _) (usubF_sub (as k))

end Ports

/-! ## 2. The visiting order is a permutation -/

section Topo

theorem pickMin_mem {k : ℕ} (a : Fin k → ℤ) :
    ∀ (l : List (Fin k)) (y : Fin k), pickMin a l = some y → y ∈ l
  | [], y, h => by simp [pickMin] at h
  | x :: xs, y, h => by
      simp only [pickMin] at h
      rcases hp : pickMin a xs with _ | y'
      · rw [hp] at h
        simp only [Option.some.injEq] at h
        subst h
        exact List.mem_cons_self
      · rw [hp] at h
        simp only at h
        split_ifs at h
        · simp only [Option.some.injEq] at h
          subst h
          exact List.mem_cons_of_mem _ (pickMin_mem a xs y' hp)
        · simp only [Option.some.injEq] at h
          subst h
          exact List.mem_cons_self

theorem topoAux_perm {k : ℕ} (e : Fin k → Fin k → Bool) (a : Fin k → ℤ) :
    ∀ (f : ℕ) (rest : List (Fin k)), (topoAux e a f rest).Perm rest
  | 0, rest => by simp [topoAux]
  | f + 1, rest => by
      simp only [topoAux]
      split
      · exact List.Perm.refl _
      · rename_i j hj
        have hjm : j ∈ rest := by
          have := pickMin_mem a _ j hj
          split_ifs at this
          · exact this
          · exact (List.mem_filter.1 this).1
        exact ((topoAux_perm e a f (rest.erase j)).cons j).trans (List.perm_cons_erase hjm).symm

/-- **`topoF` visits every factor once.** -/
theorem topoF_perm {k : ℕ} (e : Fin k → Fin k → Bool) (a : Fin k → ℤ) :
    (topoF e a).Perm (List.finRange k) :=
  topoAux_perm e a k _

end Topo

/-! ## 3. Slots, colleagues, unary nodes -/

section Slot
variable {L : ℕ}

/-- **One labelled slot at any orientation, both passes** (`QPBXLabRec.PS_slot` with the
orientation a parameter). -/
theorem PS_slotF (o : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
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
    PS (slotF o c r W T T' inner rows).1 (slotF o c r W T T' inner rows).2.1 c r
      (slotF o c r W T T' inner rows).2.2 (Xin ++ Xown) := by
  have hin' : ∀ c' r1, ∃ X1 X2 : List KRow, Cl L r1 → (X1 ++ X2).Perm Xin ∧
      FSpec (inner c' r1).1 c' r1 (inner c' r1).2.2 X1 ∧
      FSpec (revL (inner c' r1).2.1) c' (inner c' r1).2.2 r1 X2 := by
    intro c' r1
    by_cases h : Cl L r1
    · obtain ⟨X1, X2, h1, h2, h3⟩ := hin c' r1 h
      exact ⟨X1, X2, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨[], [], fun h' => absurd h' h⟩
  choose X1 X2 hX using hin'
  unfold slotF
  simp only []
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

theorem slotF_cl (o : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (hW : W ⊆ QPBXT.img (Finset.univ : Finset (Fin L))) (hCl : Cl L r)
    (hin : ∀ c' r1, Cl L r1 → Cl L (inner c' r1).2.2) :
    Cl L (slotF o c r W T T' inner rows).2.2 := by
  unfold slotF
  simp only []
  exact cl_flip (hin _ _ (cl_flip hCl ((chargeOf_sub r W _).trans hW)))
    ((chargeOf_sub _ W _).trans hW)

/-- **A colleague with its reading-point jump, both passes.** -/
theorem PS_collF (o : Bool) (j : Finset ℤ) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (Xin : List KRow)
    (hW : W ⊆ QPBXT.img (Finset.univ : Finset (Fin L)))
    (hj : j ⊆ QPBXT.img (Finset.univ : Finset (Fin L))) (hCl : Cl L r)
    (hin : ∀ c' r1, Cl L r1 → PS (inner c' r1).1 (inner c' r1).2.1 c' r1 (inner c' r1).2.2 Xin) :
    PS (collF o j c r W T T' inner).1 (collF o j c r W T T' inner).2.1 c r
      (collF o j c r W T T' inner).2.2 Xin := by
  unfold collF
  simp only
  have h1 := PS_slotF o c (flipSet r j) W T T' inner (fun _ => []) Xin [] hW (cl_flip hCl hj) hin
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
  have h2 := PS_append (PS_append (PS_portOf c j r) h1) (PS_portOf c j _)
  simpa using h2

theorem collF_cl (o : Bool) (j : Finset ℤ) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (hW : W ⊆ QPBXT.img (Finset.univ : Finset (Fin L)))
    (hj : j ⊆ QPBXT.img (Finset.univ : Finset (Fin L))) (hCl : Cl L r)
    (hin : ∀ c' r1, Cl L r1 → Cl L (inner c' r1).2.2) :
    Cl L (collF o j c r W T T' inner).2.2 := by
  unfold collF
  simp only
  exact cl_flip (slotF_cl o c _ W T T' inner _ hW (cl_flip hCl hj) hin) hj

/-- **A unary node, both passes**: a `conj` wraps its slot in its two hull-port groups. -/
theorem PS_unF (k : UKind L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (X : List KRow) (hCl : Cl L r)
    (hs : ∀ r0, Cl L r0 → PS (slot r0).1 (slot r0).2.1 c r0 (slot r0).2.2 X) :
    PS (unF k U chI chO c r slot).1 (unF k U chI chO c r slot).2.1 c r
      (unF k U chI chO c r slot).2.2 X := by
  cases k with
  | conj T =>
      unfold unF conjF
      simp only
      have hA : chI ∩ (U ∩ ndS T) ⊆ ndS T := fun x hx =>
        (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2
      have hB : chO ∩ (U ∩ ndS T) ⊆ ndS T := fun x hx =>
        (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2
      have h1 := hs _ (cl_flip hCl (hA.trans (ndS_sub T)))
      have h2 := PS_append (PS_append (PS_portsG c _ _ hA r) h1) (PS_portsG c _ _ hB _)
      simpa using h2
  | _ => exact hs r hCl

theorem unF_cl (k : UKind L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (hCl : Cl L r)
    (hs : ∀ r0, Cl L r0 → Cl L (slot r0).2.2) : Cl L (unF k U chI chO c r slot).2.2 := by
  cases k with
  | conj T =>
      unfold unF conjF
      simp only
      have hA : chI ∩ (U ∩ ndS T) ⊆ QPBXT.img (Finset.univ : Finset (Fin L)) := fun x hx =>
        ndS_sub T (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2
      have hB : chO ∩ (U ∩ ndS T) ⊆ QPBXT.img (Finset.univ : Finset (Fin L)) := fun x hx =>
        ndS_sub T (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2
      exact cl_flip (hs _ (cl_flip hCl hA)) hB
  | _ => exact hs r hCl

end Slot

/-! ## 4. The labeled term, along any guide -/

section Fl
variable {L : ℕ} (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)

theorem jump_sub (g : Gd) (p : List ℕ) (S : Finset (Fin L)) (a : LEx L) :
    g.chI p ∩ (img S ∪ usubF a) ⊆ QPBXT.img (Finset.univ : Finset (Fin L)) := fun _ hx =>
  Finset.union_subset (img_sub_univ S) (usubF_sub a) (Finset.mem_inter.1 hx).2

theorem flF_cl (U : Finset ℤ) (g : Gd) : ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
    Cl L r → Cl L (flF plusAt val keep U g τ pos c r).2.2
  | .opq e, pos, _, _, h => by
      rw [flF]
      exact cl_flip h fun x hx => ndS_sub _ (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2
  | .un k S z z' a, pos, c, r, h => by
      rw [flF]
      exact unF_cl k U _ _ c r _ h fun r0 h0 =>
        slotF_cl _ c r0 (img S) _ _ _ _ (img_sub_univ S) h0
          (fun c' r1 h1 => flF_cl U g a _ c' r1 h1)
  | .word c0 S0 z0 z0' a0 m S z z' as, pos, c, r, h => by
      rw [flF]
      simp only
      refine spineO_cl _ _ ?_ _ _ _ h
      intro j c' r' h'
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [Fin.cases_zero]
        exact slotF_cl _ c' r' (img S0) _ _ _ _ (img_sub_univ S0) h'
          (fun c'' r1 h1 => flF_cl U g a0 _ c'' r1 h1)
      · simp only [Fin.cases_succ]
        exact collF_cl _ _ c' r' (img (S k)) _ _ _ (img_sub_univ _) (jump_sub g _ (S k) (as k)) h'
          (fun c'' r1 h1 => flF_cl U g (as k) _ c'' r1 h1)

/-- The rows of the factors of a word, by factor (`0` the seed). -/
def facRows {m : ℕ} (a0 : LEx L) (as : Fin m → LEx L) (j : Fin (m + 1)) : List KRow :=
  Fin.cases (motive := fun _ => List KRow) (keptRowsOf plusAt val keep a0)
    (fun k => keptRowsOf plusAt val keep (as k)) j

theorem facRows_flatten {m : ℕ} (a0 : LEx L) (as : Fin m → LEx L) :
    ((List.finRange (m + 1)).map (facRows plusAt val keep a0 as)).flatten =
      keptRowsOf plusAt val keep a0 ++
        ((List.finRange m).map fun k => keptRowsOf plusAt val keep (as k)).flatten := by
  rw [List.finRange_succ, List.map_cons, List.flatten_cons, List.map_map]
  rfl

/-- **The two-pass trace of a labeled term along ANY guide** (and any tracked set `U`): the rows of
the two passes are a permutation of `keptRowsOf`, and pass 2 reversed restores the label. -/
theorem flF_spec (U : Finset ℤ) (g : Gd) : ∀ (τ : LEx L), LOK τ →
    ∀ (pos : List ℕ) (c : ℤ) (r : ℤ → Bool), Cl L r →
      PS (flF plusAt val keep U g τ pos c r).1 (flF plusAt val keep U g τ pos c r).2.1 c r
        (flF plusAt val keep U g τ pos c r).2.2 (keptRowsOf plusAt val keep τ)
  | .opq e, _, pos, c, r, _ => by
      have h : keptRowsOf plusAt val keep (.opq e) = [] := by simp [keptRowsOf, shellRows]
      rw [h, flF]
      exact PS_portOf c _ r
  | .un k S z z' a, hl, pos, c, r, hr => by
      rw [keptRowsOf_un, flF]
      refine PS_unF k U _ _ c r _ _ hr fun r0 h0 => ?_
      refine PS_slotF (g.ori pos) c r0 (img S) _ _ _ _ _ _ (img_sub_univ S) h0
        (fun c' r1 h1 => flF_spec U g a hl.2 _ c' r1 h1) ?_ ?_
      · intro c' s hs1 hs2 hs3
        cases k with
        | shell σ c0 κ n cs =>
            obtain ⟨hS, hσ⟩ := hl.1
            subst hS
            exact shell_rows plusAt val keep σ hσ z z' r0 _ h0
              (flF_cl plusAt val keep U g a _ c' _
                (cl_flip h0 ((chargeOf_sub _ _ _).trans (img_sub_univ σ.S))))
              s c' hs1 hs2 hs3
        | _ => rfl
      · intro c' s hs1 hs2 hs3
        cases k with
        | shell σ c0 κ n cs =>
            obtain ⟨hS, hσ⟩ := hl.1
            subst hS
            exact shell_rows plusAt val keep σ hσ z z' _ r0
              (flF_cl plusAt val keep U g a _ c' _
                (cl_flip h0 ((chargeOf_sub _ _ _).trans (img_sub_univ σ.S)))) h0
              s c' hs1 hs2 hs3
        | _ => rfl
  | .word c0 S0 z0 z0' a0 m S z z' as, hl, pos, c, r, hr => by
      rw [keptRowsOf_word, ← facRows_flatten, flF]
      simp only
      refine PS_perm (PS_append (PS_empties _ (hdrF_empties g pos m) c r)
        (PS_perm (spineO_ps _ _ (facRows plusAt val keep a0 as) ?_ ?_ _ c r hr)
          (mem_perm_flatten _ (topoF_perm _ _)))) (by simp)
      · intro j c' r' h'
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [Fin.cases_zero, facRows]
          have := PS_slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
            (tgt S0 z0' (plusAt 0)) (fun c'' r'' => flF plusAt val keep U g a0 (pos ++ [0]) c'' r'')
            (fun _ => []) (keptRowsOf plusAt val keep a0) [] (img_sub_univ _) h'
            (fun c'' r1 h1 => flF_spec U g a0 hl.1 _ c'' r1 h1)
            (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
          rwa [List.append_nil] at this
        · simp only [Fin.cases_succ, facRows]
          exact PS_collF _ _ c' r' (img (S k)) _ _ _ _ (img_sub_univ _)
            (jump_sub g _ (S k) (as k)) h'
            (fun c'' r1 h1 => flF_spec U g (as k) (hl.2 k) _ c'' r1 h1)
      · intro j c' r' h'
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [Fin.cases_zero]
          exact slotF_cl _ c' r' (img S0) _ _ _ _ (img_sub_univ S0) h'
            (fun c'' r1 h1 => flF_cl plusAt val keep U g a0 _ c'' r1 h1)
        · simp only [Fin.cases_succ]
          exact collF_cl _ _ c' r' (img (S k)) _ _ _ (img_sub_univ _) (jump_sub g _ (S k) (as k)) h'
            (fun c'' r1 h1 => flF_cl plusAt val keep U g (as k) _ c'' r1 h1)

end Fl

/-! ## 5. The root: any guide, then `gOpt` -/

/-- **The charge-flow code along an arbitrary guide** (`toTermF` is this at `gOpt`). -/
def toTermG {L : ℕ} (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) (g : Gd) : Term :=
  ⟨.node 0 .word
      ((flF plusAt val keep (usubF τ) g τ [] q fun _ => false).1 ++
        revL (flF plusAt val keep (usubF τ) g τ [] q fun _ => false).2.1) [], piv⟩

theorem toTermF_eq_G {L : ℕ} (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) :
    toTermF plusAt val keep q piv τ =
      toTermG plusAt val keep q piv τ (gOpt plusAt val keep q τ) := rfl

/-- **REC along any guide**: whatever guide the code follows, its kept rows are a permutation of
`keptRowsOf`. -/
theorem recRowsG (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (cut : Note L → Bool)
    (keep : SInfo L → KRow → Bool) (piv : PX.FH.BirthRec → Bool) (τ : CLEx L)
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) (g : Gd) :
    (QPBX.keptRows F γ L ω j i
        (toTermG (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (CD.lo (key F γ ω L j i) + 1)
          piv (toL τ) g)).Perm
      (keptRowsOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (toL τ)) := by
  have hl : LOK τ.toL := QPBXTC.lok_toL τ (QPBXTC.clok_labelingsC_root cut F γ ω j i t τ hτ)
  set plusAt := plusRun F γ ω L with hplus
  set val := QPT2RL.actRow F γ L ω with hval
  set e := key F γ ω L j i with he
  set q := CD.lo e + 1 with hq
  set H := locHist F γ L ω j e with hH
  set b := maskBits (F.n γ).τ0 ω q (mQ e) with hb
  set U := usubF τ.toL with hU
  let T : Term := toTermG plusAt val keep q piv τ.toL g
  have hprog : prog F γ L ω j e T = [QPT2Cat.Op.push] ++ histOps T.piv q H ++
      [QPT2Cat.Op.pop, QPT2Cat.Op.mask b] ++ compile T.flow := rfl
  let s0 : MSt := { init q with stack := [(q, fun _ => false, fun _ => false)] }
  have e0 : execOps [.push] (init q) = some s0 := rfl
  obtain ⟨s1, h1, k1, km, kh, kp⟩ := run_histOps T.piv H q s0 rfl
  have hr1 : s1.rows = [] := (rows_histOps T.piv H q s0 s1 h1).trans rfl
  let s2 : MSt := ⟨q, fun _ => false, fun _ => false, [], s1.mask ∪ sitesOf q b, s1.hist,
    s1.rows, s1.piv⟩
  have e2 : execOps [.pop, .mask b] s1 = some s2 := by
    simp [execOps, QPT2Cat.step, k1, s0, s2]
  obtain ⟨X1, X2, hXp, hk1, hk2⟩ := flF_spec plusAt val keep U g τ.toL hl [] q (fun _ => false)
    (fun _ _ => rfl)
  have hk : FSpec ((flF plusAt val keep U g τ.toL [] q fun _ => false).1 ++
      revL (flF plusAt val keep U g τ.toL [] q fun _ => false).2.1) (q + 0) (fun _ => false)
      (fun _ => false) (X1 ++ X2) := by
    rw [add_zero]; exact FSpec_append hk1 hk2
  have hn := FSpec_node 0 _ [] q (fun _ => false) _ _ [] hk (fun _ _ _ _ => rfl)
  obtain ⟨s3, h3, -, -, -, -, hro, -, -, -⟩ := hn s2 rfl rfl
  have hrun : execOps (prog F γ L ω j e T) (init q) = some s3 := by
    rw [hprog, execOps_append, execOps_append, execOps_append, e0, Option.bind_some, h1,
      Option.bind_some, e2, Option.bind_some]
    have : compileL [Flow.node 0 Kind.word
        ((flF plusAt val keep U g τ.toL [] q fun _ => false).1 ++
          revL (flF plusAt val keep U g τ.toL [] q fun _ => false).2.1) []] =
        compile T.flow := by simp [compileL, T, toTermG, hU]
    rw [← this]; exact h3
  have hs2 : s2.rows = [] := hr1
  unfold QPBX.keptRows QPBX.recSt
  show ((execOps (prog F γ L ω j e T) (init q)).getD (init 0)).rows |>.Perm _
  rw [hrun]
  simp only [Option.getD_some]
  rw [hro, hs2]
  simpa using hXp

/-- **REC-F (proved)**: `QPBXEncF.RecRowsFStmt`, as frozen. -/
theorem recRowsF : QPBXEncF.RecRowsFStmt := by
  intro F γ L ω j i t cut keep piv τ hτ
  rw [toTermF_eq_G]
  exact recRowsG F γ L ω j i t cut keep piv τ hτ _

/-! ## 6. KEPT-F and the assembly without the REC-F hypothesis -/

section Kept
variable {F : RuleFam} {γ : ℝ}

/-- **KEPT-F at every rule** under the hypotheses of the generic KEPT (`QPBXTCKept.kept`). -/
theorem keptF (hw : QPBXTCKept.WinRun F γ) (hε : 0 < (F.P γ).ε) (hτ : 0 < (F.n γ).τ0)
    (Y : YRuleC F γ) : KeptFStmt Y :=
  keptF_of_kept recRowsF (QPBXTCKept.kept hw hε hτ Y)

/-- **KEPT-F at the assembly's rule `YRuleF3CO`** (what `bx_F3_F` consumes). -/
theorem keptF_F3O {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) : KeptFStmt (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) :=
  keptF_of_kept recRowsF (QPBXTCLink.kept_F3O hγ)

/-- **ROWS at the new code from ROWS** (`rowsF_of_rows` with REC-F discharged). -/
theorem rowsF {Y : YRuleC F γ} (h : RowsStmtC Y) : RowsBC (toLExpF Y) :=
  rowsF_of_rows recRowsF h

end Kept

section Now
variable {P : DisorderLaw}

/-- **`bx_nowF` with REC-F discharged** (every other hypothesis as in `QPBXEncF.bx_nowF`). -/
theorem bx_nowF_rec {Kp Kf : ℝ} (hKp : Kp ≤ 193) (hKf : Kf ≤ 24924)
    (hW : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ → ∃ Cw ρw : ℝ, Cw ≤ QPConstEx.CT2 / 2 ∧
      ρw ≤ QPConstEx.ρT2 ∧
      QPBXTCWeight.WeightStmtC0 (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ)
        QPBXTCStruct.Kst Cw ρw)
    (hFS : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      CodeInjFStmt (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ))
    (hPerm : QPBXLab.DRPermStmt) (hO : OpsCFStmt) (hB : BitsCFStmt)
    (hOR : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      OpsRunStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ) 151)
    (hPR : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      PortRunStmt (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kp)
    (hBR : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      BitsRunFStmt (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      LabRunStmtF (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ) 35000)
    (hSp : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      QPBXTCLink.SpineStmt (QXFinal3.F3 P QUConst.qStar) γ)
    (hC : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      QPBXTCLink.CoincStmt (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
    (hS : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      QPBXTCSel.SelCertStmt (QXFinal3.F3 P QUConst.qStar) γ
        (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
        QPBXY.kT) :
    ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      QPBX.BXTheorem (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ
        (QXFinal3.cBX QUConst.qStar) :=
  bx_nowF hKp hKf hW hFS recRowsF hPerm hO hB hOR hPR hBR hLR hSp hC hS

end Now

end QPBXEncFRec
