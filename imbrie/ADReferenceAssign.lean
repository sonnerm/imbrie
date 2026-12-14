import imbrie.ABInvariants

/-! First-collar assignment of the actual ordinary reference, including both end bonds. -/
set_option maxHeartbeats 1000000

noncomputable section
open MBL Matrix
open scoped Classical BigOperators
namespace ImbrieModel.RegularStage.ReferenceAssign
open Birth.Geometry (Ival)
open Birth.Records (Support)
open RecordStage.Words CrowdedRun

variable {d : Setup} {L : ℕ}

/-- One occurrence in the ordinary reference. Bank entries are kept as list occurrences. -/
inductive Atom (o : ℤ) (L : ℕ)
  | field (i : Fin L)
  | bond (k : Fin (L+1))
  | bank (x : Word o L)

/-- The ordinary sites actually used by a bond. At either end this has one port;
for an empty box the one frozen bond has none. -/
def bondPorts (o : ℤ) (k : Fin (L+1)) : Finset ℤ :=
  (Finset.univ.filter fun i : Fin L => i.val = k.val ∨ i.val+1 = k.val).image
    fun i => o + i.val

def Atom.ports (a : Atom o L) : Finset ℤ :=
  match a with
  | .field i => {o + i.val}
  | .bond k => bondPorts o k
  | .bank x => x.data.supp.ports

def Atom.Touches (a : Atom o L) (B : Ival) : Prop := ∃ x ∈ a.ports, B.Mem x

theorem bank_touches (x : Word o L) (B : Ival) :
    (Atom.bank x).Touches B ↔ x.data.Touches B := Iff.rfl

def Atom.value (ω : Disorder) : Atom o L → Op L
  | .field i => diagonal fun s => ((ImbrieModel.field ω (o+i.val) * spinSign (s i) : ℝ) : ℂ)
  | .bond k => diagonal fun s => ((ImbrieModel.bond ω (o+k.val-1) * leftSpin s k * rightSpin s k : ℝ) : ℂ)
  | .bank x => x.data.expr ω

def atoms (s : State d L) : List (Atom d.o L) :=
  (List.finRange L).map Atom.field ++ (List.finRange (L+1)).map Atom.bond ++ s.bank.map Atom.bank

def total (ω : Disorder) (xs : List (Atom o L)) : Op L := (xs.map (Atom.value ω)).sum

theorem atoms_total (s : State d L) (ω : Disorder) : total ω (atoms s) = s.ref ω := by
  have hf : ((List.finRange L).map (fun i => (Atom.field i : Atom d.o L).value ω)).sum =
      ∑ i : Fin L, (Atom.field i : Atom d.o L).value ω := by
    rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  have hb : ((List.finRange (L+1)).map (fun k => (Atom.bond k : Atom d.o L).value ω)).sum =
      ∑ k : Fin (L+1), (Atom.bond k : Atom d.o L).value ω := by
    rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  simp only [total,atoms,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    State.ref,RecordStage.Words.total]
  change ((List.finRange L).map (fun i => (Atom.field i : Atom d.o L).value ω)).sum +
    ((List.finRange (L+1)).map (fun k => (Atom.bond k : Atom d.o L).value ω)).sum + _ = _
  rw [hf,hb]
  simp only [Atom.value]
  ext i j
  by_cases h : i = j
  · subst j
    simp [bareDiagonal,bareEnergy,Complex.ofReal_add,Complex.ofReal_sum,
      Matrix.sum_apply,add_assoc]
  · simp [bareDiagonal,Matrix.sum_apply,h]

/-- Each pass removes exactly the atoms touching this collar. Subsequent collars
therefore receive only atoms that did not touch an earlier collar. -/
def assign : List Ival → List (Atom o L) → List (List (Atom o L)) × List (Atom o L)
  | [], xs => ([],xs)
  | B::Bs, xs =>
    let inside := xs.filter fun x => decide (x.Touches B)
    let rest := xs.filter fun x => !decide (x.Touches B)
    let out := assign Bs rest
    (inside::out.1,out.2)

def assigned (s : State d L) (Bs : List Ival) := assign Bs (atoms s)

private theorem partition (ω : Disorder) (B : Ival) (xs : List (Atom o L)) :
    total ω (xs.filter fun x => decide (x.Touches B)) +
      total ω (xs.filter fun x => !decide (x.Touches B)) = total ω xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    by_cases h : x.Touches B <;> simp [total,h] at ih ⊢ <;> abel_nf <;> grind

theorem assign_exact (ω : Disorder) (Bs : List Ival) (xs : List (Atom o L)) :
    ((assign Bs xs).1.map (total ω)).sum + total ω (assign Bs xs).2 = total ω xs := by
  induction Bs generalizing xs with
  | nil => simp [assign]
  | cons B Bs ih =>
    simp only [assign,List.map_cons,List.sum_cons]
    rw [add_assoc,ih,partition]

theorem reference_exact (s : State d L) (ω : Disorder) (Bs : List Ival) :
    (((assigned s Bs).1.map (total ω)).sum + total ω (assigned s Bs).2) = s.ref ω := by
  rw [assigned,assign_exact,atoms_total]

theorem outside_mem (Bs : List Ival) (xs : List (Atom o L)) (x : Atom o L) :
    x ∈ (assign Bs xs).2 ↔ x ∈ xs ∧ ∀ B ∈ Bs, ¬ x.Touches B := by
  induction Bs generalizing xs with
  | nil => simp [assign]
  | cons B Bs ih =>
    simp only [assign,ih,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not,
      List.mem_cons,forall_eq_or_imp]
    tauto

theorem assign_length (Bs : List Ival) (xs : List (Atom o L)) :
    (assign Bs xs).1.length = Bs.length := by
  induction Bs generalizing xs with
  | nil => rfl
  | cons B Bs ih => simp [assign,ih]

theorem head_assigned (B : Ival) (Bs : List Ival) (xs : List (Atom o L)) (x : Atom o L) :
    x ∈ ((assign (B::Bs) xs).1.head!) ↔ x ∈ xs ∧ x.Touches B := by
  simp [assign]

theorem remaining_after_head (B : Ival) (Bs : List Ival) (xs : List (Atom o L)) :
    ((assign (B::Bs) xs).1.tail, (assign (B::Bs) xs).2) =
      assign Bs (xs.filter fun x => !decide (x.Touches B)) := by
  simp [assign]

theorem field_ports (i : Fin L) : (Atom.field i : Atom o L).ports = {o + i.val} := rfl

theorem bond_ports_mem (k : Fin (L+1)) (x : ℤ) :
    x ∈ (Atom.bond k : Atom o L).ports ↔
      ∃ i : Fin L, (i.val = k.val ∨ i.val+1 = k.val) ∧ o + i.val = x := by
  simp [Atom.ports,bondPorts]

/-- For one collar this is the exact core-plus-exterior split of the actual reference. -/
theorem singleton_reference (s : State d L) (ω : Disorder) (B : Ival) :
    total ω ((atoms s).filter fun x => decide (x.Touches B)) +
      total ω ((atoms s).filter fun x => !decide (x.Touches B)) = s.ref ω := by
  rw [partition,atoms_total]

theorem empty_reference (s : State d L) (ω : Disorder) :
    (assigned s []).1 = [] ∧ total ω (assigned s []).2 = s.ref ω := by
  simp [assigned,assign,atoms_total]

/-- A diagonal operator is local whenever its diagonal reads only the indicated sites. -/
theorem diagonal_supported_reads (S : Finset (Fin L)) (f : Config L → ℂ)
    (reads : ∀ s t, (∀ i ∈ S, s i = t i) → f s = f t) :
    MFI.SupportedOn S (diagonal f) := by
  apply Entries.support
  constructor
  · intro s t h
    exact diagonal_apply_ne _ (fun eq => h (by simp [eq]))
  · intro s t eq w
    by_cases h : s = t
    · subst t
      simp only [diagonal_apply_eq]
      apply reads
      intro i hi
      simp [splice,hi]
    · have hn : splice S s w ≠ splice S t w := by
        intro e; apply h; funext i
        by_cases hi : i ∈ S
        · simpa [splice,hi] using congrFun e i
        · exact eq i hi
      simp [diagonal_apply_ne _ hn,diagonal_apply_ne _ h]

def exterior (B : Ival) (o : ℤ) (L : ℕ) : Finset (Fin L) := (B.chainSites o L)ᶜ

theorem outside_port (B : Ival) (x : Atom o L) (h : ¬ x.Touches B)
    (i : Fin L) (hi : o+i.val ∈ x.ports) : i ∈ exterior B o L := by
  simp only [exterior,Finset.mem_compl,Ival.chainSites,Finset.mem_filter,Finset.mem_univ,true_and]
  intro hm
  exact h ⟨_,hi,hm⟩

theorem field_outside (ω : Disorder) (B : Ival) (i : Fin L)
    (h : ¬ (Atom.field i : Atom o L).Touches B) :
    MFI.SupportedOn (exterior B o L) ((Atom.field i : Atom o L).value ω) := by
  apply diagonal_supported_reads
  intro s t eq
  have hi : i ∈ exterior B o L := outside_port B _ h i (by simp [Atom.ports])
  simp [eq i hi]

theorem bond_outside (ω : Disorder) (B : Ival) (k : Fin (L+1))
    (h : ¬ (Atom.bond k : Atom o L).Touches B) :
    MFI.SupportedOn (exterior B o L) ((Atom.bond k : Atom o L).value ω) := by
  apply diagonal_supported_reads
  intro s t eq
  have left : leftSpin s k = leftSpin t k := by
    induction k using Fin.cases with
    | zero => simp [leftSpin]
    | succ i =>
      have hi : i ∈ exterior B o L := outside_port B _ h i (by
        apply (bond_ports_mem (Fin.succ i) _).mpr
        exact ⟨i,Or.inr (by simp),rfl⟩)
      simp [leftSpin,eq i hi]
  have right : rightSpin s k = rightSpin t k := by
    induction k using Fin.lastCases with
    | last => simp [rightSpin]
    | cast i =>
      have hi : i ∈ exterior B o L := outside_port B _ h i (by
        apply (bond_ports_mem i.castSucc _).mpr
        exact ⟨i,Or.inl (by simp),rfl⟩)
      simp [rightSpin,eq i hi]
  rw [left,right]

def bareAtoms (o : ℤ) (L : ℕ) : List (Atom o L) :=
  (List.finRange L).map Atom.field ++ (List.finRange (L+1)).map Atom.bond

def bareOutside (ω : Disorder) (o : ℤ) (L : ℕ) (B : Ival) : Op L :=
  total ω ((bareAtoms o L).filter fun x => !decide (x.Touches B))

theorem bareOutside_supported (ω : Disorder) (o : ℤ) (L : ℕ) (B : Ival) :
    MFI.SupportedOn (exterior B o L) (bareOutside ω o L B) := by
  have each : ∀ x ∈ (bareAtoms o L).filter (fun x => !decide (x.Touches B)),
      MFI.SupportedOn (exterior B o L) (x.value ω) := by
    intro x hx
    obtain ⟨hx,ht⟩ := List.mem_filter.mp hx
    have hn : ¬ x.Touches B := by simpa using ht
    simp only [bareAtoms,List.mem_append,List.mem_map] at hx
    rcases hx with ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩
    · exact field_outside ω B i hn
    · exact bond_outside ω B i hn
  have sum_support (xs : List (Atom o L))
      (hxs : ∀ x ∈ xs, MFI.SupportedOn (exterior B o L) (x.value ω)) :
      MFI.SupportedOn (exterior B o L) (total ω xs) := by
    induction xs with
    | nil => simp only [total,List.map_nil,List.sum_nil]; intro i hi P; simp
    | cons x xs ih =>
      have ht : ∀ x ∈ xs, MFI.SupportedOn (exterior B o L) (x.value ω) := by
        intro y hy; exact hxs y (by simp [hy])
      change MFI.SupportedOn _ (x.value ω + total ω xs)
      intro j hj P
      exact ((hxs x (by simp)) j hj P).add_right ((ih ht) j hj P)
  exact sum_support _ each

theorem total_diagonal (ω : Disorder) (xs : List (Atom o L))
    (h : ∀ x ∈ xs, (x.value ω).IsDiag) : (total ω xs).IsDiag := by
  induction xs with
  | nil => exact Matrix.isDiag_zero
  | cons x xs ih =>
    change (x.value ω + total ω xs).IsDiag
    apply Matrix.IsDiag.add (h x (by simp))
    exact ih (by intro y hy; exact h y (by simp [hy]))

theorem bareOutside_diagonal (ω : Disorder) (o : ℤ) (L : ℕ) (B : Ival) :
    (bareOutside ω o L B).IsDiag := by
  apply total_diagonal
  intro x hx
  obtain ⟨hx,_⟩ := List.mem_filter.mp hx
  simp only [bareAtoms,List.mem_append,List.mem_map] at hx
  rcases hx with ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩ <;> exact fun _ _ ne => diagonal_apply_ne _ ne

/-- Exact missing invariant: a bank entry untouched by the collar must be
supported outside it. The existing `Word.support` instead certifies only its
potentially larger declared interval. -/
def BankPortLocal (s : State d L) (ω : Disorder) (B : Ival) : Prop :=
  ∀ x ∈ s.bank, ¬ x.data.Touches B →
    MFI.SupportedOn (exterior B d.o L) (x.data.expr ω)

def BankDiagonal (s : State d L) (ω : Disorder) : Prop :=
  ∀ x ∈ s.bank, (x.data.expr ω).IsDiag

def outside (s : State d L) (ω : Disorder) (B : Ival) : Op L :=
  total ω ((atoms s).filter fun x => !decide (x.Touches B))

theorem outside_supported_of_bank (s : State d L) (ω : Disorder) (B : Ival)
    (hbank : BankPortLocal s ω B) : MFI.SupportedOn (exterior B d.o L) (outside s ω B) := by
  have each : ∀ x ∈ (atoms s).filter (fun x => !decide (x.Touches B)),
      MFI.SupportedOn (exterior B d.o L) (x.value ω) := by
    intro x hfilter
    obtain ⟨hmem,ht⟩ := List.mem_filter.mp hfilter
    have hn : ¬ x.Touches B := by simpa using ht
    simp only [atoms,List.mem_append,List.mem_map] at hmem
    rcases hmem with (⟨i,_,rfl⟩ | ⟨i,_,rfl⟩) | ⟨x,hx,rfl⟩
    · exact field_outside ω B i hn
    · exact bond_outside ω B i hn
    · exact hbank x hx hn
  have sum_support (xs : List (Atom d.o L))
      (hxs : ∀ x ∈ xs, MFI.SupportedOn (exterior B d.o L) (x.value ω)) :
      MFI.SupportedOn (exterior B d.o L) (total ω xs) := by
    induction xs with
    | nil => simp only [total,List.map_nil,List.sum_nil]; intro i hi P; simp
    | cons x xs ih =>
      have ht : ∀ x ∈ xs, MFI.SupportedOn (exterior B d.o L) (x.value ω) := by
        intro y hy; exact hxs y (by simp [hy])
      change MFI.SupportedOn _ (x.value ω + total ω xs)
      intro j hj P
      exact ((hxs x (by simp)) j hj P).add_right ((ih ht) j hj P)
  exact sum_support _ each

theorem outside_diagonal_of_bank (s : State d L) (ω : Disorder) (B : Ival)
    (hbank : BankDiagonal s ω) : (outside s ω B).IsDiag := by
  apply total_diagonal
  intro x hfilter
  obtain ⟨hmem,_⟩ := List.mem_filter.mp hfilter
  simp only [atoms,List.mem_append,List.mem_map] at hmem
  rcases hmem with (⟨i,_,rfl⟩ | ⟨i,_,rfl⟩) | ⟨x,hx,rfl⟩
  · exact fun _ _ ne => diagonal_apply_ne _ ne
  · exact fun _ _ ne => diagonal_apply_ne _ ne
  · exact hbank x hx

theorem initial_bank_diagonal (d : Setup) (mask : ℤ → Bool) (u w : Disorder) (L N j : ℕ) :
    BankDiagonal (initial d mask u L N j) w := by
  intro x hx
  simp only [initial,List.mem_map] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  have ev := (Producer.run_eval d mask u w L N j).1
  have hm : z.term w ∈ (Prefix.run d.χ d.n N mask d.γ w d.o L j).diagonal := by
    rw [← ev]
    exact List.mem_map.mpr ⟨z,hz,rfl⟩
  exact (Prefix.run_diagonal d.χ d.n N mask d.γ w d.o L j _ hm).1

theorem weak_bank_diagonal (s : State d L) (β : ℝ) (k a b N : ℕ) (u w : Disorder)
    (h : BankDiagonal s w) : BankDiagonal (RegularStage.weak s β k a b u N) w := by
  intro x hx
  change x ∈ s.bank ++ Stage.atoms s β k a b at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact Matrix.isDiag_diagonal _

theorem run_bank_diagonal (p : ScaleRun.Volume.Params) (C : ℝ) (L k : ℕ) (w : Disorder) :
    BankDiagonal (CrowdedRun.Volume.state (RegularStage.Controller.run p C L k)) w := by
  induction k with
  | zero =>
    change BankDiagonal (initial (CrowdedRun.Volume.setup p C) (Birth.Stage.hardMask p.n.τ0 p.ω) p.ω L _ _) w
    exact initial_bank_diagonal _ _ _ _ _ _ _
  | succ k ih =>
    rw [RegularStage.Controller.run]
    split
    next _ _ _ eq => simpa only [eq] using ih
    next s eq =>
      rw [eq] at ih
      have post := weak_bank_diagonal s.state p.β k (p.scale k) (p.scale (k+1))
        (p.scale (k+1)-1) p.ω w ih
      unfold RegularStage.Controller.step
      dsimp only
      split
      · exact post
      · exact post
      · exact post

theorem run_outside_diagonal (p : ScaleRun.Volume.Params) (C : ℝ) (L k : ℕ)
    (w : Disorder) (B : Ival) :
    (outside (CrowdedRun.Volume.state (RegularStage.Controller.run p C L k)) w B).IsDiag :=
  outside_diagonal_of_bank _ _ _ (run_bank_diagonal p C L k w)

/-- Every site of a declared support interval is an actual spin or control port. -/
def Covers (x : Birth.Records.Record L) : Prop :=
  ∀ z, x.supp.ival.Mem z → z ∈ x.supp.ports

theorem occ_covers (x : Occ d L b) (u : Disorder) : Covers (x.record u) := by
  intro z hz
  simp only [Occ.record, Birth.Records.Support.ports, Finset.mem_union, Ival.sites,
    Finset.mem_Icc, Ival.Mem] at *
  exact Or.inr hz

theorem covers_join (S T : Support)
    (hs : ∀ z, S.ival.Mem z → z ∈ S.ports)
    (ht : ∀ z, T.ival.Mem z → z ∈ T.ports)
    (meet : S.ival.Meets T.ival) :
    ∀ z, (S.join T).ival.Mem z → z ∈ (S.join T).ports := by
  intro z hz
  have either : S.ival.Mem z ∨ T.ival.Mem z := by
    simp only [Birth.Records.Support.join,Ival.hull,Ival.ofEnds,Ival.Mem,Ival.hi] at hz
    simp only [Ival.Meets,Ival.hi] at meet
    simp only [Ival.Mem,Ival.hi]
    omega
  have ports : (S.join T).ports = S.ports ∪ T.ports := by
    simp only [Birth.Records.Support.join,Birth.Records.Support.ports]
    ext z; simp only [Finset.mem_union]; tauto
  rw [ports,Finset.mem_union]
  exact either.elim (fun h => Or.inl (hs z h)) (fun h => Or.inr (ht z h))

theorem bracket_covers (g x : Word o L) (c w : ℝ) (t : Birth.Records.Clock)
    (meet : g.data.supp.ival.Meets x.data.supp.ival)
    (hg : Covers g.data) (hx : Covers x.data) : Covers (bracket g x c w t).data := by
  apply covers_join _ _ hx hg
  exact ⟨meet.2,meet.1⟩

theorem covers_join_over (S T : Support) (I : Ival) (inc : I ≤ S.ival)
    (meet : T.ival.Meets I)
    (hs : ∀ z, S.ival.Mem z → z ∈ S.ports)
    (ht : ∀ z, T.ival.Mem z → z ∈ T.ports) :
    ∀ z, (S.join T).ival.Mem z → z ∈ (S.join T).ports := by
  apply covers_join S T hs ht
  exact ⟨inc.1.trans meet.2,meet.1.trans inc.2⟩

theorem triad_covers (p : RecordStage.Principal L) (l r : ℕ)
    (key : RecordStage.Principal.Key p.Idx) (src : Covers p.source)
    (bank : ∀ C ∈ p.bank, Covers C) : Covers (p.triad l r key) := by
  have near (i : p.Idx) : Covers (p.atom i) ∧ (p.atom i).supp.ival.Meets p.inner := by
    have h := List.mem_filter.mp (List.get_mem p.near i)
    exact ⟨bank _ h.1,of_decide_eq_true h.2⟩
  cases key with
  | base => exact src
  | left i | right i | both i =>
    exact covers_join_over _ _ _ (Ival.le_rfl' _) (near i).2 src (near i).1
  | pair i j =>
    apply covers_join_over _ _ _ (Ival.left_le_hull ..) (near j).2
    · exact covers_join_over _ _ _ (Ival.le_rfl' _) (near i).2 src (near i).1
    · exact (near j).1

def coverRules (d : Setup) (L : ℕ) (u : Disorder) : Rules d L u where
  reg x := Covers x.data
  generator x := Covers x.data
  pre _ := True
  exposed _ _ _ := ⟨fun x _ => occ_covers x u,trivial⟩
  promoted _ h := h
  scaled _ _ h := h
  attached g x c w t meet hg hx := bracket_covers g x c w t meet hg hx
  split _ _ _ _ _ h := ⟨h,h⟩
  shells s β k a x _ hx hb z hz := by
    obtain ⟨⟨⟨l,r,key⟩,_⟩,_,rfl⟩ := List.mem_map.mp hz
    let p := Stage.principal s β k a x
    have hbank : ∀ C ∈ p.bank, Covers C := by
      intro C hC
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hC
      exact hb y hy
    exact triad_covers p l r key hx hbank

theorem run_cover (p : ScaleRun.Volume.Params) (C : ℝ) (L k : ℕ) :
    (coverRules (CrowdedRun.Volume.setup p C) L p.ω).Holds
      (CrowdedRun.Volume.state (RegularStage.Controller.run p C L k)) := by
  apply RegularStage.Controller.run_holds _ _ _ _ _ _
  · refine ⟨?_,?_,trivial⟩
    all_goals
      intro x hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
      exact occ_covers v p.ω
  · intro s β k a x hx hb z hz
    obtain ⟨⟨⟨l,r,key⟩,_⟩,_,rfl⟩ := List.mem_map.mp hz
    let P := Stage.principal s β k a x
    have hbank : ∀ C ∈ P.bank, Covers C := by
      intro C hC
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hC
      exact hb y hy
    have htri := triad_covers P l r key hx hbank
    change Covers (P.capped l r key)
    unfold RecordStage.Principal.capped
    split <;> exact htri

theorem bank_port_local_of_cover (s : State d L) (ω : Disorder) (B : Ival)
    (h : ∀ x ∈ s.bank, Covers x.data) : BankPortLocal s ω B := by
  intro x hx ht
  apply (x.support ω).mono
  intro i hi
  simp only [exterior,Finset.mem_compl,Ival.chainSites,Finset.mem_filter,Finset.mem_univ,true_and] at *
  intro hB
  exact ht ⟨_,h x hx _ hi,hB⟩

theorem run_outside_supported (p : ScaleRun.Volume.Params) (C : ℝ) (L k : ℕ)
    (ω : Disorder) (B : Ival) :
    MFI.SupportedOn (exterior B p.o L)
      (outside (CrowdedRun.Volume.state (RegularStage.Controller.run p C L k)) ω B) := by
  let s : State (CrowdedRun.Volume.setup p C) L :=
    CrowdedRun.Volume.state (RegularStage.Controller.run p C L k)
  have hc : ∀ x ∈ s.bank, Covers x.data := (run_cover p C L k).2.1
  exact outside_supported_of_bank s ω B (bank_port_local_of_cover s ω B hc)

end ImbrieModel.RegularStage.ReferenceAssign
