        let mut public = instance.anchor.root.to_vec();
        for nf in instance.nullifiers { public.extend_from_slice(&nf.to_bytes()); }
        for cm in instance.commitments { public.extend_from_slice(&cm.to_bytes()); }
        assert!(instance.value_balance == ValueSum::from_raw(FIXTURE_BALANCE));
        public.extend_from_slice(&FIXTURE_BALANCE.to_le_bytes());
        public.extend_from_slice(&instance.sighash);
        assert_eq!(&public[..], include_bytes!("../../../../public.bin"));
