use super::{InvNode, Reader};
use std::sync::OnceLock;

/// One copy of the exported frame call graph. Child addresses from all
/// invocations share a single buffer, including the common empty callee list.
#[derive(Clone, Debug)]
pub struct Invocations {
    headers: Box<[[u32; 3]]>,
    children: Box<[u32]>,
    expanded: OnceLock<Vec<InvNode>>,
}

pub(in crate::r1cs) struct FrameNode<'a> {
    pub chip_idx: usize,
    pub inv_idx: usize,
    pub child_nodes: &'a [u32],
}

impl Invocations {
    pub(super) fn read(r: &mut Reader<'_>) -> Result<Self, String> {
        let n = r.u32()? as usize;
        let mut headers = Vec::with_capacity(n);
        let mut children = Vec::new();
        for _ in 0..n {
            let end = u32::try_from(children.len()).map_err(|_| "too many frame calls")?;
            headers.push([r.u32()?, r.u32()?, end]);
            let count = r.u32()? as usize;
            if count > r.remaining / 4 {
                return Err("truncated frame calls".into());
            }
            for _ in 0..count {
                children.push(r.u32()?);
            }
        }
        Ok(Self {
            headers: headers.into(),
            children: children.into(),
            expanded: Default::default(),
        })
    }

    pub fn len(&self) -> usize {
        self.expanded.get().map_or(self.headers.len(), Vec::len)
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(in crate::r1cs) fn frame(&self, i: usize) -> FrameNode<'_> {
        if let Some(v) = self.expanded.get() {
            let f = &v[i];
            return FrameNode {
                chip_idx: f.chip_idx,
                inv_idx: f.inv_idx,
                child_nodes: &f.child_nodes,
            };
        }
        let [chip, invocation, start] = self.headers[i];
        let end = self
            .headers
            .get(i + 1)
            .map_or(self.children.len(), |h| h[2] as usize);
        FrameNode {
            chip_idx: chip as usize,
            inv_idx: invocation as usize,
            child_nodes: &self.children[start as usize..end],
        }
    }

    pub(in crate::r1cs) fn frames(&self) -> impl ExactSizeIterator<Item = FrameNode<'_>> {
        (0..self.len()).map(|i| self.frame(i))
    }
}

// Existing inspection and editing APIs still expose owned InvNodes. Once
// requested, that vector is authoritative for subsequent proof generation.
impl std::ops::Deref for Invocations {
    type Target = Vec<InvNode>;
    fn deref(&self) -> &Self::Target {
        self.expanded.get_or_init(|| {
            self.frames()
                .map(|f| InvNode {
                    chip_idx: f.chip_idx,
                    inv_idx: f.inv_idx,
                    child_nodes: f.child_nodes.to_vec(),
                })
                .collect()
        })
    }
}
impl std::ops::DerefMut for Invocations {
    fn deref_mut(&mut self) -> &mut Self::Target {
        let _ = std::ops::Deref::deref(self);
        self.headers = Box::new([]);
        self.children = Box::new([]);
        self.expanded.get_mut().unwrap()
    }
}
impl<'a> IntoIterator for &'a Invocations {
    type Item = &'a InvNode;
    type IntoIter = std::slice::Iter<'a, InvNode>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
