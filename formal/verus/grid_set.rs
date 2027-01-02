use vstd::prelude::*;

verus! {

pub assume_specification<T, F: FnOnce(&T) -> bool>[ Option::<T>::filter ](option: Option<T>, test: F) -> (result: Option<T>)
    requires
        option matches Some(value) ==> call_requires(test, (&value,)),
    ensures
        result is Some ==> result == option,
;

#[verifier::external_body]
const REL: f64 = 1e-5;

#[derive(Clone, Copy)]
struct Extent {
    west: f64,
}

uninterp spec fn slack(extent: Extent) -> f64;

uninterp spec fn inside(extent: Extent, x: f64, y: f64, eps: f64) -> bool;

impl Extent {
    #[verifier::external_body]
    fn contains(self, other: Self) -> bool {
        unimplemented!()
    }

    #[verifier::external_body]
    fn epsilon(self) -> (result: f64)
        ensures
            result == slack(self),
    {
        unimplemented!()
    }
}

#[verifier::external_body]
fn point_in(extent: Extent, x: f64, y: f64, eps: f64) -> (result: bool)
    ensures
        result == inside(extent, x, y, eps),
{
    unimplemented!()
}

#[verifier::external_body]
fn differs(text: String, other: &str) -> bool {
    text != other
}

struct Node {
    extent: Extent,
    grid_name: String,
    parent_name: String,
    children: Vec<usize>,
    inherit: Option<usize>,
}

impl Node {
    #[verifier::external_body]
    fn own_meta(&self, sample: i32, key: &str) -> String {
        unimplemented!()
    }

    #[verifier::external_body]
    fn is_named(&self, name: &str) -> bool {
        self.grid_name == name
    }
}

enum Attach {
    ParentName,
    Extent,
}

enum Hit {
    Null,
    Grid(usize),
}

#[derive(Clone, Copy)]
enum Eps {
    Horizontal,
    Strict,
}

struct GridSet {
    nodes: Vec<Node>,
    roots: Vec<usize>,
    first_root: Option<usize>,
    null: bool,
}

impl GridSet {
    spec fn wf(self) -> bool {
        &&& forall|p: int, k: int| 0 <= p < self.nodes@.len() && 0 <= k < self.nodes@[p].children@.len() ==>
            p < #[trigger] self.nodes@[p].children@[k] < self.nodes@.len()
        &&& forall|k: int| 0 <= k < self.roots@.len() ==> #[trigger] self.roots@[k] < self.nodes@.len()
        &&& forall|p: int| 0 <= p < self.nodes@.len() ==>
            ((#[trigger] self.nodes@[p]).inherit matches Some(source) ==> source < self.nodes@.len())
        &&& self.first_root matches Some(root) ==> root < self.nodes@.len()
    }

    spec fn child_added(self, old: Self, parent: int, id: int) -> bool {
        &&& self.nodes@.len() == old.nodes@.len()
        &&& 0 <= parent < old.nodes@.len()
        &&& self.nodes@[parent].children@ == old.nodes@[parent].children@.push(id as usize)
        &&& forall|p: int| 0 <= p < old.nodes@.len() && p != parent ==>
            (#[trigger] self.nodes@[p]).children == old.nodes@[p].children
        &&& forall|p: int| 0 <= p < old.nodes@.len() ==> (#[trigger] self.nodes@[p]).inherit == old.nodes@[p].inherit
    }

    #[verifier::opaque]
    spec fn holds_once_more(self, old: Self, id: int) -> bool {
        ||| {
            &&& self.roots@ == old.roots@.push(id as usize)
            &&& forall|p: int| 0 <= p < old.nodes@.len() ==>
                (#[trigger] self.nodes@[p]).children == old.nodes@[p].children
        }
        ||| {
            &&& self.roots == old.roots
            &&& exists|parent: int| {
                &&& 0 <= parent < old.nodes@.len()
                &&& (#[trigger] self.nodes@[parent]).children@ == old.nodes@[parent].children@.push(id as usize)
                &&& forall|p: int| 0 <= p < old.nodes@.len() && p != parent ==>
                    (#[trigger] self.nodes@[p]).children == old.nodes@[p].children
            }
        }
    }

    spec fn grown_from(self, old: Self) -> bool {
        &&& self.wf()
        &&& self.nodes@.len() == old.nodes@.len() + 1
        &&& self.roots == old.roots
        &&& self.first_root == old.first_root
        &&& forall|p: int| 0 <= p < old.nodes@.len() ==> (#[trigger] self.nodes@[p]).children == old.nodes@[p].children
        &&& self.nodes@[old.nodes@.len() as int].children@.len() == 0
        &&& self.nodes@.len() <= usize::MAX
    }

    proof fn child_added_keeps_order(self, before: Self, parent: int, id: int)
        requires
            before.wf(),
            self.child_added(before, parent, id),
            parent < id < before.nodes@.len() <= usize::MAX,
            self.roots == before.roots,
            self.first_root == before.first_root,
        ensures
            self.wf(),
    {
        assert forall|p: int, k: int| 0 <= p < self.nodes@.len() && 0 <= k < self.nodes@[p].children@.len() implies
            p < #[trigger] self.nodes@[p].children@[k] < self.nodes@.len() by {
            if k < before.nodes@[p].children@.len() {
                assert(self.nodes@[p].children@[k] == before.nodes@[p].children@[k]);
            }
        }
    }

    proof fn one_child_more(self, old: Self, pushed: Self, parent: int)
        requires
            pushed.grown_from(old),
            self.child_added(pushed, parent, old.nodes@.len() as int),
            parent < old.nodes@.len(),
            self.roots == old.roots,
        ensures
            self.holds_once_more(old, old.nodes@.len() as int),
    {
        reveal(GridSet::holds_once_more);
        assert(self.nodes@[parent].children@ == old.nodes@[parent].children@.push(old.nodes@.len() as usize));
        assert forall|p: int| 0 <= p < old.nodes@.len() && p != parent implies
            (#[trigger] self.nodes@[p]).children == old.nodes@[p].children by {
            assert(pushed.nodes@[p].children == old.nodes@[p].children);
        }
    }

    proof fn one_root_more(self, old: Self, pushed: Self)
        requires
            pushed.grown_from(old),
            self.nodes == pushed.nodes,
            self.roots@ == old.roots@.push(old.nodes@.len() as usize),
        ensures
            self.holds_once_more(old, old.nodes@.len() as int),
    {
        reveal(GridSet::holds_once_more);
    }

    spec fn holds(self, id: int, x: f64, y: f64, mode: Eps) -> bool {
        let extent = self.nodes@[id].extent;
        inside(extent, x, y, if mode is Horizontal { slack(extent) } else { 0.0f64 })
    }

    spec fn no_child_holds(self, id: int, x: f64, y: f64, mode: Eps) -> bool {
        forall|k: int| 0 <= k < self.nodes@[id].children@.len() ==>
            !self.holds(#[trigger] self.nodes@[id].children@[k] as int, x, y, mode)
    }

    // verus-mirror:start gridset_insert
    // prod: fn insert(&mut self, mut node: Node, attach: Attach) {
    // verus-begin
    fn insert(&mut self, mut node: Node, attach: Attach)
        requires
            old(self).wf(),
            node.children@.len() == 0,
        ensures
            final(self).wf(),
            final(self).nodes@.len() == old(self).nodes@.len() + 1,
            final(self).holds_once_more(*old(self), old(self).nodes@.len() as int),
    {
    // verus-end
        let own_type = node.own_meta(-1, "TYPE");
        node.inherit = if own_type.is_empty() {
            self.first_root
                // prod: .filter(|&root| !self.local_type(root).is_empty())
                // verus-begin
                .filter(|root: &usize| -> (kept: bool)
                    requires self.wf(), *root < self.nodes@.len(),
                    { !self.local_type(*root).is_empty() })
                // verus-end
        } else {
            None
        };
        let parent = node.parent_name.clone();
        let name = node.grid_name.clone();
        let id = self.nodes.len();
        self.nodes.push(node);
        // verus-begin
        let ghost pushed = *self;
        proof {
            assert forall|p: int, k: int| 0 <= p < id && 0 <= k < old(self).nodes@[p].children@.len() implies
                p < #[trigger] pushed.nodes@[p].children@[k] < id by {
                assert(old(self).nodes@[p].children@[k] < id);
            }
            assert(self.nodes.len() == self.nodes@.len());
            assert(self.grown_from(*old(self)));
        }
        // verus-end
        if !parent.is_empty() {
            if let Some(pid) = self.find_name(&parent, id) {
                let fits = self.nodes[pid].extent.contains(self.nodes[id].extent);
                if matches!(attach, Attach::ParentName) || fits {
                    self.nodes[pid].children.push(id);
                    // verus-begin
                    proof {
                        assert(self.child_added(pushed, pid as int, id as int));
                        self.child_added_keeps_order(pushed, pid as int, id as int);
                        self.one_child_more(*old(self), pushed, pid as int);
                    }
                    // verus-end
                    return;
                }
            } else if matches!(attach, Attach::ParentName) {
                self.roots.push(id);
                self.note_root(id);
                proof { self.one_root_more(*old(self), pushed); } // verus
                return;
            }
        } else if !name.is_empty() {
            self.roots.push(id);
            self.note_root(id);
            proof { self.one_root_more(*old(self), pushed); } // verus
            return;
        }
        let kind = self.nodes[id].own_meta(-1, "TYPE");
        // prod: let host = self.roots.iter().copied().find(|&root| {
        // verus-begin
        let host = self.roots.iter().find(|held: &&usize| -> (chosen: bool)
            requires
                self.wf(),
                id < self.nodes@.len(),
                **held < self.nodes@.len(),
            ensures
                chosen ==> **held != id,
        {
            let root = **held;
        // verus-end
            root != id
                && (kind.is_empty() || self.kind_of(root) == kind)
                && self.nodes[root].extent.contains(self.nodes[id].extent)
        });
        // prod: if let Some(root) = host {
        if let Some(&root) = host { // verus
            self.nest(root, id);
            // verus-begin
            proof {
                let parent = choose|p: int| p < id && #[trigger] self.child_added(pushed, p, id as int);
                self.one_child_more(*old(self), pushed, parent);
            }
            // verus-end
        } else {
            self.roots.push(id);
            self.note_root(id);
            proof { self.one_root_more(*old(self), pushed); } // verus
        }
    }
    // verus-mirror:end gridset_insert

    // verus-mirror:start gridset_note_root
    // prod: fn note_root(&mut self, id: usize) {
    // verus-begin
    fn note_root(&mut self, id: usize)
        requires
            old(self).wf(),
            id < old(self).nodes@.len(),
        ensures
            final(self).wf(),
            final(self).nodes == old(self).nodes,
            final(self).roots == old(self).roots,
            final(self).first_root is Some,
    {
    // verus-end
        if self.first_root.is_none() {
            self.first_root = Some(id);
        }
    }
    // verus-mirror:end gridset_note_root

    // verus-mirror:start gridset_nest
    // prod: fn nest(&mut self, parent: usize, id: usize) {
    // verus-begin
    fn nest(&mut self, parent: usize, id: usize)
        requires
            old(self).wf(),
            parent < id < old(self).nodes@.len(),
            forall|p: int, k: int| 0 <= p < old(self).nodes@.len() && 0 <= k < old(self).nodes@[p].children@.len() ==>
                #[trigger] old(self).nodes@[p].children@[k] < id,
        ensures
            final(self).wf(),
            final(self).roots == old(self).roots,
            final(self).nodes@.len() == old(self).nodes@.len(),
            final(self).first_root == old(self).first_root,
            exists|p: int| p < id && #[trigger] final(self).child_added(*old(self), p, id as int),
    {
    // verus-end
        let extent = self.nodes[id].extent;
        let mut place = parent;
        // prod: while let Some(child) = self.nodes[place]
        while let Some(&child) = self.nodes[place] // verus
            .children
            .iter()
            // prod: .copied()
            // prod: .find(|&child| self.nodes[child].extent.contains(extent))
            // verus-begin
            .find(|child: &&usize| -> (inside: bool)
                requires **child < self.nodes@.len(),
                { self.nodes[**child].extent.contains(extent) })
            invariant
                self == old(self),
                self.wf(),
                place < id < self.nodes@.len(),
                forall|p: int, k: int| 0 <= p < self.nodes@.len() && 0 <= k < self.nodes@[p].children@.len() ==>
                    #[trigger] self.nodes@[p].children@[k] < id,
            decreases id - place,
            // verus-end
        {
            place = child;
        }
        self.nodes[place].children.push(id);
        // verus-begin
        proof {
            assert(self.child_added(*old(self), place as int, id as int));
            assert(self.nodes.len() == self.nodes@.len());
            self.child_added_keeps_order(*old(self), place as int, id as int);
        }
        // verus-end
    }
    // verus-mirror:end gridset_nest

    // verus-mirror:start gridset_find_name
    // prod: fn find_name(&self, name: &str, skip: usize) -> Option<usize> {
    // verus-begin
    fn find_name(&self, name: &str, skip: usize) -> (result: Option<usize>)
        ensures
            result matches Some(index) ==> index < self.nodes@.len() && index != skip,
    {
    // verus-end
        self.nodes
            .iter()
            .enumerate()
            // prod: .find_map(|(index, node)| (index != skip && node.grid_name == name).then_some(index))
            // verus-begin
            .find_map(|item: (usize, &Node)| -> (named: Option<usize>)
                ensures named matches Some(index) ==> index == item.0 && index != skip,
                { let (index, node) = item; if index != skip && node.is_named(name) { Some(index) } else { None } })
            // verus-end
    }
    // verus-mirror:end gridset_find_name

    // verus-mirror:start gridset_local_type
    // prod: fn local_type(&self, id: usize) -> String {
    // verus-begin
    fn local_type(&self, id: usize) -> String
        requires
            self.wf(),
            id < self.nodes@.len(),
    {
    // verus-end
        self.nodes[id].own_meta(-1, "TYPE")
    }
    // verus-mirror:end gridset_local_type

    // verus-mirror:start gridset_kind_of
    // prod: fn kind_of(&self, id: usize) -> String {
    // verus-begin
    fn kind_of(&self, id: usize) -> String
        requires
            self.wf(),
            id < self.nodes@.len(),
    {
    // verus-end
        self.meta_of(id, -1, "TYPE")
    }
    // verus-mirror:end gridset_kind_of

    // verus-mirror:start gridset_meta_of
    // prod: fn meta_of(&self, id: usize, sample: i32, key: &str) -> String {
    // verus-begin
    fn meta_of(&self, id: usize, sample: i32, key: &str) -> String
        requires
            self.wf(),
            id < self.nodes@.len(),
    {
    // verus-end
        let own = self.nodes[id].own_meta(sample, key);
        if !own.is_empty() {
            return own;
        }
        if let Some(source) = self.nodes[id].inherit {
            return self.nodes[source].own_meta(sample, key);
        }
        String::new()
    }
    // verus-mirror:end gridset_meta_of

    // verus-mirror:start gridset_locate
    // prod: fn locate(&self, x: f64, y: f64, eps_mode: Eps) -> Option<Hit> {
    // verus-begin
    fn locate(&self, x: f64, y: f64, eps_mode: Eps) -> (result: Option<Hit>)
        requires
            self.wf(),
        ensures
            result matches Some(Hit::Grid(id)) ==> id < self.nodes@.len() && self.holds(id as int, x, y, eps_mode)
                && self.no_child_holds(id as int, x, y, eps_mode),
            result matches Some(Hit::Null) ==> self.null,
    {
    // verus-end
        if self.null {
            return Some(Hit::Null);
        }
        // prod: for &root in &self.roots {
        // verus-begin
        for &root in it: &self.roots
            invariant
                self.wf(),
                it.seq() == self.roots@.as_ref(),
        {
            assert(root == self.roots@[it.index()]);
        // verus-end
            let eps = match eps_mode {
                Eps::Horizontal => self.nodes[root].extent.epsilon(),
                Eps::Strict => 0.0,
            };
            if point_in(self.nodes[root].extent, x, y, eps) {
                return Some(Hit::Grid(self.deepest(root, x, y, eps_mode)));
            }
        }
        None
    }
    // verus-mirror:end gridset_locate

    // verus-mirror:start gridset_locate_type
    // prod: fn locate_type(&self, kind: &str, x: f64, y: f64) -> Option<Hit> {
    // verus-begin
    fn locate_type(&self, kind: &str, x: f64, y: f64) -> (result: Option<Hit>)
        requires
            self.wf(),
        ensures
            result matches Some(Hit::Grid(id)) ==> id < self.nodes@.len() && self.holds(id as int, x, y, Eps::Strict)
                && self.no_child_holds(id as int, x, y, Eps::Strict),
            result matches Some(Hit::Null) ==> self.null,
    {
    // verus-end
        if self.null {
            return Some(Hit::Null);
        }
        // prod: for &root in &self.roots {
        // verus-begin
        for &root in it: &self.roots
            invariant
                self.wf(),
                it.seq() == self.roots@.as_ref(),
        {
            assert(root == self.roots@[it.index()]);
        // verus-end
            // prod: if self.kind_of(root) != kind {
            if differs(self.kind_of(root), kind) { // verus
                continue;
            }
            if point_in(self.nodes[root].extent, x, y, 0.0) {
                return Some(Hit::Grid(self.deepest(root, x, y, Eps::Strict)));
            }
        }
        None
    }
    // verus-mirror:end gridset_locate_type

    // verus-mirror:start gridset_deepest
    // prod: fn deepest(&self, id: usize, x: f64, y: f64, eps_mode: Eps) -> usize {
    // verus-begin
    fn deepest(&self, id: usize, x: f64, y: f64, eps_mode: Eps) -> (result: usize)
        requires
            self.wf(),
            id < self.nodes@.len(),
        ensures
            id <= result < self.nodes@.len(),
            result == id || self.holds(result as int, x, y, eps_mode),
            self.no_child_holds(result as int, x, y, eps_mode),
    {
    // verus-end
        let mut place = id;
        while let Some(child) = self.child_at(place, x, y, eps_mode)
            // verus-begin
            invariant
                self.wf(),
                id <= place < self.nodes@.len(),
                place == id || self.holds(place as int, x, y, eps_mode),
            ensures
                self.no_child_holds(place as int, x, y, eps_mode),
            decreases self.nodes@.len() - place,
            // verus-end
        {
            place = child;
        }
        place
    }
    // verus-mirror:end gridset_deepest

    // verus-mirror:start gridset_child_at
    // prod: fn child_at(&self, id: usize, x: f64, y: f64, eps_mode: Eps) -> Option<usize> {
    // verus-begin
    fn child_at(&self, id: usize, x: f64, y: f64, eps_mode: Eps) -> (result: Option<usize>)
        requires
            self.wf(),
            id < self.nodes@.len(),
        ensures
            result matches Some(child) ==> id < child < self.nodes@.len() && self.holds(child as int, x, y, eps_mode),
            result is None ==> self.no_child_holds(id as int, x, y, eps_mode),
    {
    // verus-end
        // prod: for &child in &self.nodes[id].children {
        // verus-begin
        for &child in it: &self.nodes[id].children
            invariant
                self.wf(),
                id < self.nodes@.len(),
                it.seq() == self.nodes@[id as int].children@.as_ref(),
                forall|k: int| 0 <= k < it.index() ==>
                    !self.holds(#[trigger] self.nodes@[id as int].children@[k] as int, x, y, eps_mode),
        {
            assert(child == self.nodes@[id as int].children@[it.index()]);
        // verus-end
            let eps = match eps_mode {
                Eps::Horizontal => self.nodes[child].extent.epsilon(),
                Eps::Strict => 0.0,
            };
            if point_in(self.nodes[child].extent, x, y, eps) {
                return Some(child);
            }
        }
        None
    }
    // verus-mirror:end gridset_child_at
}

// verus-mirror:start snap_index
// prod: fn snap_index(index: i32, fraction: f64, limit: i32) -> Option<(i32, f64)> {
// verus-begin
fn snap_index(index: i32, fraction: f64, limit: i32) -> (result: Option<(i32, f64)>)
    requires
        index < i32::MAX,
        limit > 0,
    ensures
        result matches Some((place, _)) ==> -1 <= place < limit && (limit > 1 ==> 0 <= place && place + 1 < limit)
            && index - 1 <= place <= index + 1,
{
// verus-end
    if index < 0 {
        if index == -1 && fraction > 1.0 - 10.0 * REL {
            Some((0, 0.0))
        } else {
            None
        }
    } else if index + 1 >= limit {
        if index + 1 == limit && fraction < 10.0 * REL {
            Some((index - 1, 1.0))
        } else {
            None
        }
    } else {
        Some((index, fraction))
    }
}
// verus-mirror:end snap_index

} // verus!

fn main() {}
