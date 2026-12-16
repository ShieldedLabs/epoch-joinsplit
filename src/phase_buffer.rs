//! Owned proving buffers. A large buffer owns anonymous pages so its footprint
//! is returned to the OS on drop, even when a later proof uses different sizes.
use memmap2::MmapMut;
use std::fmt;
use std::marker::PhantomData;
use std::ops::{Deref, DerefMut};

use super::field::F128;

pub(crate) struct PhaseBuffer<T: Copy>(Storage<T>);

enum Storage<T> {
    Heap(Vec<T>),
    Pages {
        mapping: MmapMut,
        len: usize,
        element: PhantomData<T>,
    },
}

impl<T: Copy> PhaseBuffer<T> {
    fn pages(len: usize) -> Option<MmapMut> {
        let bytes = len
            .checked_mul(size_of::<T>())
            .expect("phase buffer size overflow");
        if bytes < 16 * 1024 {
            return None;
        }
        let pages = MmapMut::map_anon(bytes).ok()?;
        (pages.as_ptr().align_offset(align_of::<T>()) == 0).then_some(pages)
    }

    // The caller initialized the first len elements of the aligned mapping
    // returned by pages(). T is Copy and never requires a destructor.
    unsafe fn from_initialized(mapping: MmapMut, len: usize) -> Self {
        Self(Storage::Pages {
            mapping,
            len,
            element: PhantomData,
        })
    }

    pub(crate) fn filled(len: usize, value: T) -> Self {
        let Some(mut pages) = Self::pages(len) else {
            return vec![value; len].into();
        };
        let ptr = pages.as_mut_ptr().cast::<T>();
        // The exclusive mapping has room for exactly len aligned elements. Do
        // not form a typed slice until every element has been initialized.
        unsafe {
            for i in 0..len {
                ptr.add(i).write(value);
            }
            Self::from_initialized(pages, len)
        }
    }

    pub(crate) fn resize(&mut self, len: usize, value: T) {
        if len <= self.len() {
            self.truncate(len);
        } else {
            let mut next = Self::filled(len, value);
            next[..self.len()].copy_from_slice(self);
            *self = next;
        }
    }

    pub(crate) fn truncate(&mut self, len: usize) {
        match &mut self.0 {
            Storage::Heap(v) => {
                v.truncate(len);
                if v.capacity() - v.len() >= 1 << 17 {
                    v.shrink_to_fit();
                }
            }
            Storage::Pages { len: old_len, .. } => *old_len = (*old_len).min(len),
        }
    }
}

impl PhaseBuffer<F128> {
    pub(crate) fn zeroed_field(len: usize) -> Self {
        let Some(pages) = Self::pages(len) else {
            return vec![F128::ZERO; len].into();
        };
        // Anonymous pages start zeroed. Both field representations define ZERO
        // as sixteen zero bytes. Untouched witness padding stays demand-zero.
        unsafe { Self::from_initialized(pages, len) }
    }
}

impl<T: Copy> From<Vec<T>> for PhaseBuffer<T> {
    fn from(values: Vec<T>) -> Self {
        Self(Storage::Heap(values))
    }
}
impl<T: Copy> Default for PhaseBuffer<T> {
    fn default() -> Self {
        Vec::new().into()
    }
}
impl<T: Copy> Deref for PhaseBuffer<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        match &self.0 {
            Storage::Heap(v) => v,
            // from_initialized establishes alignment, length and validity.
            Storage::Pages { mapping, len, .. } => unsafe {
                std::slice::from_raw_parts(mapping.as_ptr().cast::<T>(), *len)
            },
        }
    }
}
impl<T: Copy> DerefMut for PhaseBuffer<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        match &mut self.0 {
            Storage::Heap(v) => v,
            // The exclusive borrow also excludes all aliases to the mapping.
            Storage::Pages { mapping, len, .. } => unsafe {
                std::slice::from_raw_parts_mut(mapping.as_mut_ptr().cast::<T>(), *len)
            },
        }
    }
}
impl<T: Copy> Clone for PhaseBuffer<T> {
    fn clone(&self) -> Self {
        let Some(&first) = self.first() else {
            return Self::default();
        };
        let mut copy = Self::filled(self.len(), first);
        copy.copy_from_slice(self);
        copy
    }
}
impl<T: Copy + fmt::Debug> fmt::Debug for PhaseBuffer<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.deref().fmt(f)
    }
}

#[cfg(test)]
impl<T: Copy + PartialEq> PartialEq for PhaseBuffer<T> {
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}
